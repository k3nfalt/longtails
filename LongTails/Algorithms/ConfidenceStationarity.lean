import LongTails.Algorithms.HighProbabilityStationarity

namespace LongTails.Algorithms.ConfidenceStationarity

open OracleTemplate LongTails.Algorithms.HighProbabilityStationarity
open LongTails.Setups.HighProbabilityStationarity

variable (q : Params)

noncomputable def gain : ℝ := Real.log (1 + gradientScale q / q.σ)

noncomputable def pilot : ℕ :=
  ⌈2 ^ 32 * (noiseScale q ^ 2 / q.ε ^ 2 +
    gradientScale q / gain q * (confidence q + 4) / (steps q * q.ε))⌉₊

noncomputable def solver : Algorithm q.E q.E q.E :=
  QueryPlan.algorithm (seedLaw q) q.x0 q.x0 _ (fun τ =>
    method (radius q) (stepSize q) q.ε (accuracy q) (levels q) (pilot q) (clipSize q)
      (steps q) (rounds q) 8 (blockSize q) (by norm_num) q.x0 τ)

end LongTails.Algorithms.ConfidenceStationarity
