import LongTails.Proofs.PowerMarginPanelChain

open Real Finset

namespace LongTails.Proofs.PowerMarginPanel
open PowerMarginPrefix

variable {n : ℕ}

lemma move {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    a*z ≤ a*log (a/b) + b*exp z - a := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (z-log (a/b))) ha.le
  rw [exp_sub,exp_log (div_pos ha hb),div_div_eq_mul_div,
    mul_div_cancel₀ _ ha.ne'] at he
  linarith

lemma shift_total {T R : Trial n} (hT : balanced T) (hR : balanced R)
    (f : Tape n → ℝ) (b : ℝ) :
    (∑ t, T.mass n t * f t) ≤ b-1 +
      (∑ t, R.mass n t * exp (f t-b)) +
      ∑ i : Fin n, ∑ t, T.mass i t * (8*(T.p i t true-R.p i t true)^2) := by
  have h := sum_le_sum (s:=univ) fun t _ => move (full hT t) (full hR t) (f t-b)
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib,←sum_mul,T.total n le_rfl] at h
  linarith only [h,chain_total hT hR]

end LongTails.Proofs.PowerMarginPanel
