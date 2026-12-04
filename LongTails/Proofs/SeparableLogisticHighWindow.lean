import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveHard
import LongTails.Proofs.SeparableLogisticThreeHighCompact
import LongTails.Proofs.SeparableLogisticWindowBudget

namespace LongTails.Proofs.SeparableLogisticHighWindow

open Real LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

noncomputable def divisor (c H : ℝ) :=
  if H^2 ≤ 10^45*c then (if 10^200 ≤ H then (10:ℝ)^97 else (10:ℝ)^215)
  else SeparableLogisticWindowBudget.divisor c H

lemma overlap : exp (100:ℝ) ≤ 10^45 := by
  apply (log_le_log_iff (exp_pos _) (by positivity)).mp
  have z:=log_le_log (by norm_num : 0<(2:ℝ)^13) (by norm_num : (2:ℝ)^13 ≤ 10^4)
  rw [log_pow,log_pow] at z
  rw [log_exp,log_pow]
  norm_num only [Nat.cast_ofNat] at z ⊢
  linarith only [z,log_two_gt_d9]

lemma core {p : Params} (I : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<log 2) (hn : (p.n:ℕ)=3) {η : ℝ} (rate : 0<η) (t : ℕ) :
    let c:=(p.R/p.γ)^2;let H:=1/sqrt p.ε
    33/4+1/10^6 ≤ c → 3 ≤ H →
    t ≤ ⌊c*min H (c*(1+log (max 1 (H/c))))/divisor c H⌋₊ →
    ∃D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c H big good price
  have cp : 0<c := sq_pos_of_pos (div_pos rp gp)
  have hp : 0<H := by linarith only [good]
  have sc : p.ε*H^2=1 := by dsimp only [H];rw [div_pow,one_pow,sq_sqrt ep.le];field_simp
  let Q:=c*min H (c*(1+log (max 1 (H/c))))
  have qp : 0 ≤ Q := mul_nonneg cp.le (le_min hp.le (mul_nonneg cp.le (by linarith only [log_nonneg (le_max_left 1 (H/c))])))
  have qh : Q ≤ c*H := mul_le_mul_of_nonneg_left (min_le_left ..) cp.le
  unfold divisor at price
  by_cases high : H^2 ≤ 10^45*c
  · rw [ite_eq_left high] at price
    by_cases large : 10^200 ≤ H
    · rw [ite_eq_left large] at price
      have pay : (t:ℝ) ≤ Q/10^97 := (Nat.cast_le.mpr price).trans (Nat.floor_le (div_nonneg qp (by norm_num)))
      exact LogisticUniformCollision.HighBox.all_steps hn rate rp gp ep sc large high t
        (pay.trans (div_le_div_of_nonneg_right qh (by norm_num)))
    · rw [ite_eq_right large] at price
      have pay : (t:ℝ) ≤ Q/10^215 := (Nat.cast_le.mpr price).trans (Nat.floor_le (div_nonneg qp (by norm_num)))
      exact SeparableLogisticThreeHighCompact.bounded rp gp ep (by omega) rate sc good (le_of_not_ge large)
        (by change 4 ≤ c;linarith only [big]) t (pay.trans (div_le_div_of_nonneg_right qh (by norm_num)))
  · rw [ite_eq_right high] at price
    apply SeparableLogisticWindowBudget.core I rp gp ep eu hn rate t big _ price
    apply le_max_of_le_right
    apply (le_div_iff₀ (exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left overlap cp.le).trans (by nlinarith only [not_le.mp high])

end LongTails.Proofs.SeparableLogisticHighWindow
