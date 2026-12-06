import LongTails.Proofs.SeparableLogisticTrajectory
import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticOneLink.TransferThreshold

noncomputable section

lemma scalarCap {B l p e : ℝ} (bp : 0 < B) (lp : 0 < l) :
    let w := Real.sigmoid (-(B*p))
    let z := Real.sigmoid (-(B*(p+l*w-e)))
    B*l*z*(1-w) ≤ Real.exp (B*e) := by
  intro w z
  have odds : Real.exp (-(B*p)) * (1-w) = w := by
    dsimp only [w]
    rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
    field_simp
    ring
  have upper : z ≤ Real.exp (-(B*p)) * Real.exp (-(B*l*w)) * Real.exp (B*e) := by
    rw [←Real.exp_add, ←Real.exp_add, show -(B*p) + -(B*l*w) + B*e = -(B*(p+l*w-e)) by ring]
    exact LongTails.Proofs.SeparableLogisticFiring.sigmoid_neg_le_exp _
  have damping : B*l*w * Real.exp (-(B*l*w)) ≤ 1 := by
    rw [Real.exp_neg, ←div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (B*l*w)]
  calc
    _ ≤ B*l*(Real.exp (-(B*p)) * Real.exp (-(B*l*w)) * Real.exp (B*e))*(1-w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper (mul_pos bp lp).le)
        (sub_nonneg.mpr (Real.sigmoid_lt_one _).le)
    _ = B*l*(Real.exp (-(B*p))*(1-w)) * Real.exp (-(B*l*w)) * Real.exp (B*e) := by ring
    _ = B*l*w * Real.exp (-(B*l*w)) * Real.exp (B*e) := by rw [odds]
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le damping

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def externalDrive (x : I → E) (B : ℝ) (t : ℕ) (i : I) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, weight x B t j * ⟪x j, x i⟫)

lemma transfer (x : I → E) {B : ℝ} (bp : 0 < B) (t : ℕ) (i : I) (nz : 0 < ‖x i‖) :
    let w := weight x B t i
    let z := weight x B (t+1) i
    Real.log (B*‖x i‖^2*z*(1-w)) ≤ B * externalDrive x B t i := by
  intro w z
  let p := ⟪point x B t, x i⟫
  let l := ‖x i‖^2
  let e := externalDrive x B t i
  have nextScore : ⟪point x B (t+1), x i⟫ = p+l*w-e := by
    change ⟪point x B t + (∑ j, weight x B t j • x j), x i⟫ = _
    rw [inner_add_left, sum_inner]
    simp only [real_inner_smul_left]
    dsimp only [e, externalDrive]
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
    dsimp only [p, l, w]
    ring
  have bound := scalarCap (p:=p) (e:=e) bp (sq_pos_of_pos nz)
  change B*l*Real.sigmoid (-(B*(p+l*w-e)))*(1-w) ≤ Real.exp (B*e) at bound
  rw [←nextScore] at bound
  have pos : 0 < B*l*z*(1-w) :=
    mul_pos (mul_pos (mul_pos bp (sq_pos_of_pos nz)) (Real.sigmoid_pos _))
      (sub_pos.mpr (Real.sigmoid_lt_one _))
  exact (Real.log_le_log pos bound).trans_eq (Real.log_exp _)

lemma necessaryScale (x : I → E) {B c l q C : ℝ} (cp : 0 < c) (lp : 0 < l) (qp : 0 < q)
    (large : c^2 ≤ B) (t : ℕ) (i : I) (self : l ≤ ‖x i‖^2)
    (before : weight x B t i ≤ 1/2) (after : q/c ≤ weight x B (t+1) i)
    (drive : externalDrive x B t i ≤ C/c^3) :
    c^3 * Real.log (c*l*q/2) ≤ B*C := by
  have bp := (sq_pos_of_pos cp).trans_le large
  have nz : 0 < ‖x i‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    rw [←h] at self
    linarith only [self, lp]
  have logBound := transfer x bp t i nz
  have input : c*l*q/2 ≤ B*‖x i‖^2*weight x B (t+1) i*(1-weight x B t i) := by
    have pair := mul_le_mul (mul_le_mul large self lp.le bp.le) after (div_pos qp cp).le (mul_nonneg bp.le (sq_nonneg _))
    have four := mul_le_mul pair (show (1/2:ℝ) ≤ 1-weight x B t i by linarith only [before]) (by norm_num)
      (mul_nonneg (mul_nonneg bp.le (sq_nonneg _)) (Real.sigmoid_nonneg _))
    have eq : c^2*l*(q/c)*(1/2) = c*l*q/2 := by field_simp
    exact eq ▸ four
  have logs := (Real.log_le_log (show 0 < c*l*q/2 by positivity) input).trans logBound
  have cap := logs.trans (mul_le_mul_of_nonneg_left drive bp.le)
  rw [←mul_div_assoc, le_div_iff₀ (pow_pos cp 3)] at cap
  simpa only [mul_comm (c^3)] using cap

lemma thresholdOrSmall (x:I→E) {B c l q C:ℝ} (bp:0<B) (cp:0<c) (lp:0<l) (qp:0<q)
    (fee:C≤c) (t:ℕ) (i:I) (self:l≤‖x i‖^2)
    (before:weight x B t i≤1/2) (after:q/c≤weight x B (t+1) i)
    (drive:externalDrive x B t i≤C/c^3):
    B≤6*c/(l*q) ∨ c^3*Real.log (c*l*q/2)≤B*C:=by
  by_cases large:c^2≤B
  · exact Or.inr (necessaryScale x cp lp qp large t i self before after drive)
  left
  have nz:0<‖x i‖:=lt_of_le_of_ne (norm_nonneg _) (by
    intro eq
    rw [←eq] at self
    linarith only [self,lp,show (0:ℝ)^2=0 by norm_num])
  have heat:=transfer x bp t i nz
  let z:=B*‖x i‖^2*weight x B (t+1) i*(1-weight x B t i)
  have zpos:0<z:=mul_pos (mul_pos (mul_pos bp (sq_pos_of_pos nz)) (Real.sigmoid_pos _))
    (sub_pos.mpr (Real.sigmoid_lt_one _))
  have gt:0<c^3:=pow_pos cp 3
  have d:=mul_le_mul_of_nonneg_left drive bp.le
  rw [←mul_div_assoc] at d
  have cub:B*C≤c^3:=by
    have bc:=mul_le_mul_of_nonneg_left fee bp.le
    nlinarith only [bc,mul_le_mul_of_nonneg_right (le_of_not_ge large) cp.le]
  have h:Real.log z≤1:=heat.trans (d.trans ((div_le_one gt).mpr cub))
  have top:z≤3:=(Real.exp_log zpos).symm.le.trans ((Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le)
  have prod:=mul_le_mul (mul_le_mul_of_nonneg_left self bp.le) after (div_pos qp cp).le (mul_nonneg bp.le (sq_nonneg _))
  have src:=mul_le_mul prod (show (1/2:ℝ)≤1-weight x B t i by linarith only [before])
    (by norm_num) (mul_nonneg (mul_nonneg bp.le (sq_nonneg _)) (Real.sigmoid_nonneg _))
  change B*l*(q/c)*(1/2)≤z at src
  apply (le_div_iff₀ (mul_pos lp qp)).mpr
  have eq:B*l*(q/c)*(1/2)*c=B*(l*q)/2:=by field_simp
  linarith only [mul_le_mul_of_nonneg_right (src.trans top) cp.le,eq]

end
end LongTails.Proofs.SeparableLogisticOneLink.TransferThreshold
