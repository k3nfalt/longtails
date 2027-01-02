import LongTails.Proofs.SignedQSLaw
import LongTails.Proofs.SignedSupply
import LongTails.Proofs.SignedBarrier

noncomputable section

open Real Lower LongTails.Proofs.SignedPower LongTails.Proofs.SignedRates

namespace LongTails.Proofs.SignedSupply

lemma feasible_some : ∃ r, feasible r :=
  feasible_of_ramp (ramp_of_timerLaw (by norm_num) (by norm_num)
    (timerLaw_three_halves (by norm_num) (by norm_num)))

open scoped Classical in
def r : ℕ := Nat.find feasible_some

lemma feasible_r : feasible r := by
  classical
  exact Nat.find_spec feasible_some

def fixed : Supply := Classical.choose (exists_supply feasible_r)

lemma fixed_spec :
    fixed.L = r ∧ fixed.M = r ∧ fixed.ζ = allowance r :=
  Classical.choose_spec (exists_supply feasible_r)

lemma ratio_eq : ratio fixed = 2 * base fixed := by
  unfold base ratio
  ring

lemma exponent : 1/2 < log (base fixed) / log (2 * base fixed) := by
  rw [← ratio_eq]
  exact SignedBarrier.strict_power fixed

end LongTails.Proofs.SignedSupply
