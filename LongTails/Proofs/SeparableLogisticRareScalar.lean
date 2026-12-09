import LongTails.Proofs.SeparableLogisticModerate

open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticRareScalar

lemma slow_path {B X A c d : ℝ} (k T : ℕ) (hB : 0 < B) (hk : 1 ≤ (k : ℝ))
    (hX : 1 ≤ X) (hd : 0 < d) (hscale : B*d ≤ 2*X)
    (hc : c ≤ 0) (hcd : -c ≤ d) (hc' : -c ≤ 1)
    (M U : ℕ → ℝ) (hinitM : M 0=0) (hinitU : U 0=0)
    (hsM : ∀ t,M (t+1)=M t+B*k*Real.sigmoid (-(A+M t+c*U t)))
    (hsU : ∀ t,U (t+1)=U t+B*Real.sigmoid (-(Real.log X+c*M t+d*U t)))
    (hghost : T*(B*k*Real.exp (-(A/2))) ≤ 1)
    (hroom : Real.log (1+T*(Real.exp 6-1)) ≤ A/2) :
    ∀ t ≤ T, Real.exp (Real.log X+c*M t+d*U t) ≤ X*(1+t*(Real.exp 6-1)) := by
  have hXp : 0 < X := by linarith
  have hk' : (0:ℝ)<k := by linarith
  have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have hM (t : ℕ) : 0 ≤ M t := by
    induction t with
    | zero => rw [hinitM]
    | succ t ih => rw [hsM]; exact add_nonneg ih (mul_nonneg (mul_nonneg hB.le hk'.le) (Real.sigmoid_nonneg _))
  have hU (t : ℕ) : 0 ≤ U t := by
    induction t with
    | zero => rw [hinitU]
    | succ t ih => rw [hsU]; exact add_nonneg ih (mul_nonneg hB.le (Real.sigmoid_nonneg _))
  have hg (t : ℕ) (ht : t ≤ T) : M t ≤ t*(B*k*Real.exp (-(A/2))) ∧
      Real.exp (d*U t) ≤ 1+t*(Real.exp 6-1) := by
    induction t with
    | zero => simp [hinitM,hinitU]
    | succ t ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have ht' : (t : ℝ) ≤ T := by exact_mod_cast (by omega : t ≤ T)
      have hm : M t ≤ 1 := h₁.trans ((mul_le_mul_of_nonneg_right ht' (by positivity)).trans hghost)
      have hu : d*U t ≤ A/2 := by
        have hh := h₂.trans (by linarith [mul_le_mul_of_nonneg_right ht' hC] :
          1+t*(Real.exp 6-1) ≤ 1+T*(Real.exp 6-1))
        have hl := Real.log_le_log (Real.exp_pos _) hh
        rw [Real.log_exp] at hl
        exact hl.trans hroom
      have hz : A/2 ≤ A+M t+c*U t := by nlinarith [mul_le_mul_of_nonneg_right hcd (hU t),hM t]
      have hy : -(Real.log X+c*M t+d*U t) ≤ 1-Real.log X-d*U t := by
        nlinarith [mul_le_mul_of_nonneg_right hc' (hM t)]
      have hrat : B*d*Real.sigmoid (-(Real.log X+c*M t+d*U t)) ≤ 6*Real.exp (-(d*U t)) := by
        have hh := (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr hy)
        rw [Real.exp_sub,Real.exp_sub,Real.exp_log hXp] at hh
        have hh' := mul_le_mul hscale hh (Real.sigmoid_nonneg _) (by positivity : 0 ≤ 2*X)
        rw [Real.exp_neg]
        have he : 2*X*((Real.exp 1/X)/Real.exp (d*U t)) = 2*Real.exp 1*(Real.exp (d*U t))⁻¹ := by field_simp
        rw [he] at hh'
        nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (inv_nonneg.mpr (Real.exp_pos (d*U t)).le)]
      constructor
      · rw [hsM,Nat.cast_succ]
        have hh := (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg hz))
        nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hB.le hk'.le)]
      · have hh := mass_increment (Δ := d*(U (t+1)-U t)) (C := 6) (mul_nonneg hd.le (hU t)) (by
          rw [hsU]; nlinarith only [hrat])
        rw [show d*U t+d*(U (t+1)-U t)=d*U (t+1) by ring] at hh
        rw [Nat.cast_succ]; linarith
  intro t ht
  have h := Real.exp_le_exp.mpr (show Real.log X+c*M t+d*U t ≤ Real.log X+d*U t by
    linarith [mul_nonpos_of_nonpos_of_nonneg hc (hM t)])
  rw [Real.exp_add (Real.log X) (d*U t),Real.exp_log hXp] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hg t ht).2 hXp.le)

end LongTails.Proofs.SeparableLogisticRareScalar
