import LongTails.Setups.HiddenGeometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix OracleTemplate LongTails.Setups.HiddenGeometry

namespace LongTails.Algorithms.AdaptiveGeometry

noncomputable section

variable {d : ℕ}

def mass (t : ℕ) : ℝ := (t : ℝ) * (t + 1) / 32

def weight (t : ℕ) : ℝ := ((t : ℝ) + 1) / 16

structure State (d : ℕ) where
  t : ℕ
  F : MetricMatrix d
  G : Point d
  y : Point d

def scale (R ε : ℝ) (T : ℕ) : ℝ := ε * T ^ 2 / (256 * R ^ 2)

def start (d : ℕ) (R ε : ℝ) (T : ℕ) : State d :=
  ⟨0, scale R ε T • (1 : MetricMatrix d), 0, 0⟩

def probe (s : State d) : Point d :=
  (mass (s.t + 1))⁻¹ • (mass s.t • s.y - weight s.t • (s.F⁻¹ *ᵥ s.G))

def trial (x : Point d) (F : MetricMatrix d) (g : Point d) : Point d :=
  x - (1 / 8 : ℝ) • (F⁻¹ *ᵥ g)

def learn (F : MetricMatrix d) (r : Point d) : MetricMatrix d :=
  F + (r ⬝ᵥ (F⁻¹ *ᵥ r))⁻¹ • vecMulVec r r

def update (s : State d) (g h : Point d) : State d :=
  if g ⬝ᵥ (s.F⁻¹ *ᵥ g) ≤ 2 * (h ⬝ᵥ (s.F⁻¹ *ᵥ g)) then
    ⟨s.t + 1, s.F, s.G + weight s.t • g, trial (probe s) s.F g⟩
  else
    { s with F := learn s.F (g - h) }

structure Run (d : ℕ) where
  T : ℕ
  k : ℕ
  current : State d
  output : Point d

def initial (p : Public) : Run p.d := ⟨1, 0, start p.d p.R p.ε 1, 0⟩

def advance (p : Public) (r : Run p.d) (s : State p.d) : Run p.d :=
  if r.k + 1 = r.T then
    ⟨2 * r.T, 0, start p.d p.R p.ε (2 * r.T), s.y⟩
  else
    { r with k := r.k + 1, current := s }

def algorithm (p : Public) : Algorithm (Point p.d) (Point p.d) (Point p.d) where
  State := Run p.d × Option (Point p.d)
  initial _ := (initial p, none)
  query st := (0, match st.2 with
    | none => probe st.1.current
    | some g => trial (probe st.1.current) st.1.current.F g)
  update st h := match st.2 with
    | none => (st.1, some h)
    | some g => (advance p st.1 (update st.1.current g h), none)
  output st := st.1.output

end

end LongTails.Algorithms.AdaptiveGeometry
