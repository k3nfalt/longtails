import LongTails.Setups.IntermittentPairedGradients

open OracleTemplate LongTails.Setups.IntermittentPairedGradients

namespace LongTails.Algorithms.LocalAcceleration

noncomputable section

def mass (K i : ℕ) : ℝ := (i : ℝ)^2 / (K : ℝ)^2

def weight (K i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / (K : ℝ)^2

def height (t : ℕ) : ℝ := t + 4

def speed (q : ℝ) (t : ℕ) : ℝ := 4 * q * height t

def anchor (q : ℝ) (t : ℕ) : ℝ := q * t * height t

def scale (q : ℝ) (t : ℕ) : ℝ := q * (height t)^2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mix (q : ℝ) (K t i : ℕ) (z w u : E) : E :=
  (scale q t * mass K (i+1))⁻¹ •
    ((scale q t * mass K i) • w + (weight K i * anchor q t) • z +
    (weight K i * speed q t) • u)

def point (q : ℝ) (K t i : ℕ) (z : E) (s : E × E × E) : E :=
  mix q K t i z s.1 s.2.1

def step (q : ℝ) (K t i : ℕ) (z v : E) (s : E × E × E) (g : E) : E × E × E :=
  let l := weight K i
  let y := (1+l)⁻¹ • (s.2.1 + l • v - (l * speed q t) • g)
  (mix q K t i z s.1 y, y, (mass K (i+1))⁻¹ • (mass K i • s.2.2 + l • y))

def estimate (t : ℕ) (a gx gz : E) := if t = 0 then gx else gx - gz + a

def finish (s : E × E × E) : E × E := (s.1, (2 : ℝ)⁻¹ • (s.2.1 + s.2.2))

def plan (q : ℝ) (K t : ℕ) (z v a : E) : ℕ → ℕ → E × E × E → Program E
  | 0, _, s => .done (finish s)
  | n+1, i, s =>
    .pair (point q K t i z s) z fun gx gz =>
      plan q K t z v a n (i+1) (step q K t i z v s (estimate t a gx gz))

def request (q : ℝ) (p : Params) (t : ℕ) (z v : p.E) : Option p.E → Query p
  | none => .batch z
  | some a => .localWork fun j =>
    if j.val = 0 then plan q p.K t z v a p.K 0 (z, v, v) else .done (0, 0)

universe u

def algorithm (q : ℝ) (p : Params.{u}) :
    Algorithm.{u,u,u} (Query p) (ℕ → p.E × p.E) p.E where
  State := ℕ × (p.E × p.E) × Option p.E
  initial _ := (0, (p.x0, p.x0), none)
  query s := (0, request q p s.1 s.2.1.1 s.2.1.2 s.2.2)
  update s reply :=
    match s.2.2 with
    | none => (s.1, s.2.1, some (reply 0).1)
    | some _ => (s.1+1, reply 0, none)
  output s := s.2.1.1

def output (q : ℝ) (p : Params) := (algorithm q p).output

end

end LongTails.Algorithms.LocalAcceleration
