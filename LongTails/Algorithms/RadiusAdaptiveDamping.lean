import LongTails.Setups.SegmentGeneralizedSmoothConvex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LongTails.Algorithms.RadiusAdaptiveDamping

open OracleTemplate LongTails.Setups.RadiusOnlyGeneralizedSmoothConvex

structure State (E : Type*) where
  k : ℕ
  A : ℝ
  x : E
  v : E

noncomputable def scale (k : ℕ) : ℝ := 1 + Real.sqrt k / 128

noncomputable def floorWeight (C θ : ℝ) : ℝ := C * Real.exp (-(2 * θ + 2))

noncomputable def trial (C θ A : ℝ) : ℝ :=
  min (max (floorWeight C θ) (A / θ)) (max C (Real.sqrt (C * A)))

noncomputable def rebate (L0 L1 θ G : ℝ) : ℝ :=
  if 2 * L0 * Real.exp (2 * θ) ≤ L1 * G then θ / (L1 * G) else 0

noncomputable def accepted (L0 L1 θ A t G : ℝ) : ℝ :=
  min t ((A / t + 1) / (8 * (L0 + L1 * G)) + rebate L0 L1 θ G)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def blend (A t : ℝ) (x v : E) : E :=
  (A / (A + t)) • x + (t / (A + t)) • v

noncomputable def point (L0 : ℝ) (s : State E) : E :=
  blend s.A (trial (1 / (16 * L0)) (scale s.k) s.A) s.x s.v

noncomputable def advance (L0 L1 : ℝ) (s : State E) (g : E) : State E :=
  let t := trial (1 / (16 * L0)) (scale s.k) s.A
  let b := accepted L0 L1 (scale s.k) s.A t ‖g‖
  let z := point L0 s - (1 / (4 * (L0 + L1 * ‖g‖))) • g
  let w := b / t
  ⟨s.k + 1, s.A + b,
    (((1 - w) * s.A) / (s.A + b)) • s.x + ((w * (s.A + t)) / (s.A + b)) • z,
    s.v - b • g⟩

def initial (x0 : E) : State E := ⟨0, 0, x0, x0⟩

def output (s : State E) : E := s.x

noncomputable def algorithm (p : Public) : Algorithm p.E p.E p.E where
  State := State p.E
  initial _ := initial p.x0
  query s := (0, point p.L0 s)
  update := advance p.L0 p.L1
  output := output

end LongTails.Algorithms.RadiusAdaptiveDamping
