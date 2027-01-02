import LongTails.Setups.RandomizedGdSchedule
import LongTails.Proofs.SignedConstants
import LongTails.Proofs.SignedFinite

namespace LongTails.Theorems.SignedGdLowerBound

open OracleTemplate Real LongTails.Proofs
open LongTails.Proofs.SignedSupply LongTails.Proofs.SignedRates

noncomputable def b : ℝ := base fixed
noncomputable def K : ℕ := ⌈cut fixed⌉₊

noncomputable def budget : (let S := LongTails.Setups.RandomizedGdSchedule.spec;
    S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let p := Real.log b / Real.log (2*b)
  if q.ε ≤ 1/(2*b)^K then ⌊(1/q.ε)^p/b⌋₊+1 else ⌈(√(1/q.ε)-1)/2⌉₊

theorem result : NonConvergence LongTails.Setups.RandomizedGdSchedule.spec budget := by
  apply (SignedExecution.lower_iff budget).mpr
  intro q hq law n hn
  simp only [budget, b, K, ← ratio_eq] at hn
  split_ifs at hn with ht
  · exact SignedBarrier.fail fixed q hq law n ht hn
  · exact SignedFinite.quadratic q hq law n hn

end LongTails.Theorems.SignedGdLowerBound
