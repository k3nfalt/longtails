import LongTails.Proofs.SeparableLogisticShadow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LongTails.Proofs.SeparableLogisticBoxInverse

variable {ι : Type*} [Fintype ι]

noncomputable def odds (t : ℝ) : ℝ := Real.log ((1-t)/t)

end LongTails.Proofs.SeparableLogisticBoxInverse
