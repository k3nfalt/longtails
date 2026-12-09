import LongTails.GaussNewtonOracle
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace LongTails.GaussNewtonOracle

open Set Metric
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def Minorizing (h : Y → ℝ) (I : Instance E Y) : Prop :=
  ConvexOn ℝ univ h ∧ LipschitzWith 1 h ∧
    ∀ x y, h (I.F x + I.J x (y-x)) ≤ h (I.F y)

end LongTails.GaussNewtonOracle
