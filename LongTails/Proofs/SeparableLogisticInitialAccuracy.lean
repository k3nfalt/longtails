import LongTails.Proofs.SeparableLogisticStableDescent
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticStableDescent
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticInitialAccuracy

lemma compare {p : Params} (D : Data p) (w z : Point p) :
    loss D w-loss D z ≤ ⟪w-z,gradient D w⟫ := by
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    softplus_tangent ⟪w,signed D i⟫ ⟪z,signed D i⟫
  rw [Finset.sum_add_distrib] at hh
  simp only [gradient,inner_neg_right,real_inner_smul_right,inner_sum,inner_sub_left,loss]
  rw [← sub_div,div_le_iff₀ hn]
  field_simp [hn.ne']
  simp only [sub_mul,Finset.sum_sub_distrib] at hh
  simp only [mul_comm] at hh ⊢
  linarith

set_option maxHeartbeats 600000 in
lemma near_horizon {p : Params} (D : Instance p) (hγ : 0 < p.γ)
    (hε : p.ε < Real.log 2) (hd : Real.log 2-p.ε ≤ 1/32) :
    let η := 1/(8*p.R^2)
    let K := ⌈1024*(p.R/p.γ)^2*(Real.log 2-p.ε)⌉₊
    loss D.val ((step D.val η)^[K] 0) ≤ p.ε := by
  obtain ⟨hR,_⟩ := rows_scaled D hγ
  obtain ⟨u,hu,hsep⟩ := exists_separator D hγ
  let d := Real.log 2-p.ε
  have hd' : 0 < d := sub_pos.mpr hε
  let η := 1/(8*p.R^2)
  let z := (16*d/p.γ) • u
  let w := fun t : ℕ => (step D.val η)^[t] (0 : Point p)
  let K := ⌈1024*(p.R/p.γ)^2*d⌉₊
  have hη : 0 < η := by dsimp [η]; positivity
  have hηR : η*p.R^2=1/8 := by dsimp [η]; field_simp
  have hz : loss D.val z ≤ Real.log 2-2*d := by
    have hx (i : Fin p.n) : 8*d ≤ ⟪z,signed D.val i⟫ := by
      change _ ≤ ⟪(16*d/p.γ) • u,signed D.val i⟫
      rw [real_inner_smul_left]
      calc
        _ = (16*d/p.γ)*(p.γ/2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsep i) (by positivity)
    have hh : term (8*d) ≤ Real.log 2-2*d := by
      have h := local_model 0 (-(8*d)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith)
      simp only [zero_sub,neg_neg,neg_zero,Real.sigmoid_zero] at h
      have h₀ : term 0=Real.log 2 := by norm_num [term]
      rw [h₀] at h
      change d ≤ 1/32 at hd
      nlinarith only [h,mul_le_mul_of_nonneg_right hd hd'.le,hd'.le]
    have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
    unfold loss
    rw [div_le_iff₀ hn]
    calc
      _ ≤ ∑ _i : Fin p.n, (Real.log 2-2*d) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Real.log_le_log (by positivity) (add_le_add_right
          (Real.exp_le_exp.mpr (neg_le_neg (hx i))) 1)).trans hh
      _ = _ := by simp [mul_comm]; ring
  have hdstep (t : ℕ) (hsmall : loss D.val (w t) ≤ Real.log 2) :
      loss D.val (w (t+1)) ≤ loss D.val (w t)-η/2*‖gradient D.val (w t)‖^2 := by
    have hs : η*p.R^2*loss D.val (w t) ≤ 1/8 := by rw [hηR]; linarith [Real.log_two_lt_d9]
    simpa only [w,Function.iterate_succ_apply'] using step_bound D hη hR hs
  have hsmall (t : ℕ) : loss D.val (w t) ≤ Real.log 2 := by
    induction t with
    | zero => exact (loss_zero D.val).le
    | succ t ih => linarith [hdstep t ih,mul_nonneg (div_nonneg hη.le (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖gradient D.val (w t)‖)]
  have hmono : Antitone (fun t => loss D.val (w t)) := by
    apply antitone_nat_of_succ_le
    intro t
    linarith [hdstep t (hsmall t),mul_nonneg (div_nonneg hη.le (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖gradient D.val (w t)‖)]
  change loss D.val (w K) ≤ p.ε
  by_contra! hfail
  have grow (t : ℕ) (ht : t ≤ K) : ‖w t-z‖^2+(t : ℝ)*(2*η*d) ≤ ‖z‖^2 := by
    induction t with
    | zero => simp [w]
    | succ t ih =>
      have hstep : ‖w (t+1)-z‖^2+2*η*d < ‖w t-z‖^2 := by
        have hhit := hfail.trans_le (hmono ht)
        have hgap : d < loss D.val (w (t+1))-loss D.val z := by dsimp only [d] at hz ⊢; linarith
        have hc := compare D.val (w t) z
        have hh := hdstep t (hsmall t)
        rw [show w (t+1)=step D.val η (w t) from Function.iterate_succ_apply' _ _ _,step]
        rw [sub_right_comm,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hη,mul_pow]
        nlinarith only [mul_lt_mul_of_pos_left hgap hη,mul_le_mul_of_nonneg_left hc hη.le,
          mul_le_mul_of_nonneg_left hh hη.le]
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have hK : 1024*(p.R/p.γ)^2*d ≤ (K : ℝ) := Nat.le_ceil _
  have he : ‖z‖^2 = (1024*(p.R/p.γ)^2*d)*(2*η*d) := by
    dsimp [z,η]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,mul_one]
    field_simp; ring
  have hdist := grow K le_rfl
  have hke := mul_le_mul_of_nonneg_right hK (show 0 ≤ 2*η*d by positivity)
  have hzero : w K=z := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w K-z)]))
  rw [hzero] at hfail
  dsimp [d] at hz
  linarith

end LongTails.Proofs.SeparableLogisticInitialAccuracy
