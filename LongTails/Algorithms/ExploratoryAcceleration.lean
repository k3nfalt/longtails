import LongTails.Setups.AdaptiveNormMixture
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix OracleTemplate LongTails.Setups.AdaptiveNormMixture

namespace LongTails.Algorithms.ExploratoryAcceleration

noncomputable section

open Classical

def β (p : Public) := 1 + Real.log p.k

def factor (p : Public) (i : Fin p.k) := Real.sqrt (β p + p.c i)

def radius (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (i : Fin p.k) :=
  W / (factor p i * m i)

def reg (p : Public) (W : ℝ) (i : Fin p.k) := W / factor p i ^ 2

def temp (p : Public) (W : ℝ) := W / β p

def score (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) (v : Vec p.d) :=
  radius p W m i * (G ⬝ᵥ v) - reg p W i * (p.H i).ψ v

def arm (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) : Vec p.d :=
  Classical.epsilon fun v => (p.H i).N v ≤ 1 ∧
    ∀ y, (p.H i).N y ≤ 1 → score p W m G i y ≤ score p W m G i v

def value (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :=
  score p W m G i (arm p W m G i)

def raw (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :=
  Real.exp (value p W m G i / temp p W)

def prob (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :=
  raw p W m G i / ∑ j, raw p W m G j

def mix (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) : Vec p.d :=
  ∑ i, (prob p W m G i * radius p W m i) • arm p W m G i

def mass (t : ℕ) : ℝ := (t : ℝ) * (t + 1) / 256

def weight (t : ℕ) : ℝ := ((t : ℝ) + 1) / 128

def scale (p : Public) (T : ℕ) := p.ε * (T : ℝ) ^ 2 / 2048

structure State (p : Public) where
  T : ℕ
  t : ℕ
  b : ℕ
  m : Fin p.k → ℝ
  F : Mat p.d
  G : Vec p.d
  y : Vec p.d
  output : Vec p.d

variable {p : Public}

def start (p : Public) (T : ℕ) (m : Fin p.k → ℝ) (out : Vec p.d) : State p :=
  ⟨T, 0, 0, m, (scale p T / p.R ^ 2) • 1, 0, 0, out⟩

def initial (p : Public) (g : Vec p.d) : State p :=
  start p 1 (fun i => dual (p.H i) g) 0

def center (s : State p) (G : Vec p.d) :=
  mix p (scale p s.T) s.m G + if s.b < s.T then s.F⁻¹ *ᵥ G else 0

def blend (s : State p) (G : Vec p.d) :=
  (mass (s.t + 1))⁻¹ • (mass s.t • s.y + weight s.t • center s G)

def probe (s : State p) := blend s s.G

def nextG (s : State p) (g : Vec p.d) := s.G - weight s.t • g

def trial (s : State p) (g : Vec p.d) := blend s (nextG s g)

def violation (s : State p) (S : Vec p.d) (q : ℝ) (i : Fin p.k) :=
  s.m i ^ 2 * q < scale p s.T * dual (p.H i) S ^ 2

def learn {d : ℕ} (F : Mat d) (S : Vec d) := F + (S ⬝ᵥ (F⁻¹ *ᵥ S))⁻¹ • vecMulVec S S

def accept (s : State p) (g : Vec p.d) : State p :=
  if s.t + 1 = s.T then start p (2 * s.T) s.m (trial s g)
  else { s with t := s.t + 1, G := nextG s g, y := trial s g }

def decideTrial (s : State p) (g S : Vec p.d) (q : ℝ) : State p :=
  if h : ∃ i, violation s S q i then
    { s with m := Function.update s.m h.choose (2 * s.m h.choose) }
  else if s.b < s.T ∧ 4 * q < S ⬝ᵥ (s.F⁻¹ *ᵥ S) then
    { s with b := s.b + 1, F := learn s.F S }
  else accept s g

def update (s : State p) (g h : Vec p.d) : State p :=
  decideTrial s g (g - h) ((g - h) ⬝ᵥ (probe s - trial s g))

def algorithm (p : Public) : Algorithm (Vec p.d) (Vec p.d) (Vec p.d) where
  State := Option (State p × Option (Vec p.d))
  initial _ := none
  query st := (0, match st with
    | none => 0
    | some (s, none) => probe s
    | some (s, some g) => trial s g)
  update st h := match st with
    | none => if h = 0 then none else some (initial p h, none)
    | some (s, none) => some (s, some h)
    | some (s, some g) => some (update s g h, none)
  output st := match st with
    | none => 0
    | some (s, _) => s.output

end

end LongTails.Algorithms.ExploratoryAcceleration
