import LongTails.Proofs.SeparableLogisticComparator
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticComparator
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticStable

noncomputable def term (s : ℝ) := Real.log (1+Real.exp (-s))

lemma term_pos (s : ℝ) : 0 < term s := Real.log_pos (by linarith [Real.exp_pos (-s)])

lemma sigmoid_eq (s : ℝ) : Real.sigmoid (-s)=Real.exp (-s)/(1+Real.exp (-s)) := by
  rw [Real.sigmoid_neg,Real.sigmoid_def]
  field_simp; ring

lemma weight_le_term (s : ℝ) : Real.sigmoid (-s) ≤ term s := by
  have hp : 0 < 1+Real.exp (-s) := by positivity
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hh
  rw [Real.sigmoid_neg,Real.sigmoid_def,term]
  linarith

lemma local_model (s d : ℝ) (hd : |d| ≤ 1) :
    term (s-d) ≤ term s + Real.sigmoid (-s)*(d+d^2) := by
  have h₁ : 0 < 1+Real.exp (-(s-d)) := by positivity
  have h₂ : 0 < 1+Real.exp (-s) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at h
  have he : (1+Real.exp (-(s-d)))/(1+Real.exp (-s))-1 =
      Real.sigmoid (-s)*(Real.exp d-1) := by
    rw [sigmoid_eq,show -(s-d) = -s+d by ring,Real.exp_add]
    field_simp; ring
  rw [he] at h
  have hr := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using hd)
  simp only [Real.norm_eq_abs,sq_abs] at hr
  have hr' : Real.exp d-1 ≤ d+d^2 := by linarith [(abs_le.mp hr).2]
  unfold term
  linarith [mul_le_mul_of_nonneg_left hr' (Real.sigmoid_nonneg (-s))]

lemma mass_le_loss {p : Params} (D : Data p) (w : Point p) : mass D w ≤ loss D w :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => weight_le_term ⟪w,signed D i⟫) (by positivity)

lemma loss_pos {p : Params} (D : Data p) (w : Point p) : 0 < loss D w :=
  div_pos (Finset.sum_pos (fun i _ => term_pos ⟪w,signed D i⟫) Finset.univ_nonempty)
    (by exact_mod_cast p.n.pos)

lemma loss_le_mass {p : Params} (D : Data p) (w : Point p)
    (hsmall : (p.n : ℝ)*loss D w ≤ 1/8) : loss D w ≤ 2*mass D w := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hsum : (∑ i,term ⟪w,signed D i⟫) ≤ 1/8 := by
    unfold loss at hsmall; rwa [mul_div_cancel₀ _ hn.ne'] at hsmall
  have it (i : Fin p.n) : term ⟪w,signed D i⟫ ≤ 2*Real.sigmoid (-⟪w,signed D i⟫) := by
    let s := ⟪w,signed D i⟫
    have ht : term s ≤ 1/8 :=
      (Finset.single_le_sum (fun j _ => (term_pos ⟪w,signed D j⟫).le) (Finset.mem_univ i)).trans hsum
    have he : Real.exp (-s) ≤ 1 := by
      by_contra! h
      have hh := Real.log_lt_log (by norm_num : (0:ℝ)<2) (show 2 < 1+Real.exp (-s) by linarith)
      unfold term at ht; linarith [Real.log_two_gt_d9]
    change term s ≤ 2*Real.sigmoid (-s)
    rw [sigmoid_eq,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-s) by positivity)
    unfold term
    nlinarith [mul_le_mul_of_nonneg_right hlog (Real.exp_pos (-s)).le,
      mul_le_mul_of_nonneg_left he (Real.exp_pos (-s)).le]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => it i
  rw [← Finset.mul_sum] at hh
  change (∑ i,term ⟪w,signed D i⟫)/_ ≤ 2*(_/_)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hn]
  exact hh

lemma lower_grad {p : Params} (D : Instance p) (w : Point p) (hγ : 0 < p.γ) :
    p.γ/2*mass D.val w ≤ ‖gradient D.val w‖ := by
  obtain ⟨u,hu,hs⟩ := exists_separator D hγ
  let q := fun i => Real.sigmoid (-⟪w,signed D.val i⟫)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (hs i)
    (Real.sigmoid_nonneg (-⟪w,signed D.val i⟫))
  have h := real_inner_le_norm u (-gradient D.val w)
  rw [hu,one_mul,norm_neg] at h
  apply le_trans _ h
  simp only [gradient,neg_neg,real_inner_smul_right,inner_sum]
  change _ ≤ (p.n : ℝ)⁻¹*(∑ i, q i*⟪u,signed D.val i⟫)
  rw [← Finset.sum_mul] at hh
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  simpa only [mass,div_eq_inv_mul,q,mul_left_comm,mul_comm,mul_assoc] using
    mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)

end LongTails.Proofs.SeparableLogisticStable
