import LongTails.Proofs.SeparableLogisticShadow

namespace LongTails.Proofs.SeparableLogisticShadowScale

lemma log_scale {B Z V : ℝ} (T : ℕ) (hB : 0 < B) (hZ : 0 < Z) (hV : 0 < V)
    (hbig : 4*Z*((T : ℝ)+4)^2 ≤ B*V^2) :
    ((T : ℝ)+4)*Real.log (Z*B) ≤ B*V := by
  have hz := Real.sqrt_pos.mpr (mul_pos hZ hB)
  have hs := Real.sq_sqrt (mul_nonneg hZ.le hB.le)
  have hl : Real.log (Z*B) ≤ 2*Real.sqrt (Z*B) := by
    have h := Real.log_le_sub_one_of_pos hz
    conv_lhs => rw [← hs,Real.log_pow]
    push_cast
    linarith
  have hκ : 2*((T : ℝ)+4)*Real.sqrt (Z*B) ≤ B*V := by
    have hsq : (2*((T : ℝ)+4)*Real.sqrt (Z*B))^2 ≤ (B*V)^2 := by
      simp only [mul_pow,hs]
      nlinarith only [mul_le_mul_of_nonneg_right hbig hB.le]
    nlinarith only [hsq,mul_pos hB hV,show 0 ≤ 2*((T : ℝ)+4)*Real.sqrt (Z*B) by positivity]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (by linarith)

lemma initialized_errors {B Z V C H δ D r : ℝ} (T : ℕ)
    (hB : 1 ≤ B) (hZ : 2 ≤ Z) (hr : 0 ≤ r) (hcard : r+2 ≤ Z)
    (hδ : 8 ≤ δ*Z) (hD : 4 ≤ D*Z) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (he : H+C ≤ (r+1)*Real.exp (-(B*V)))
    (hlog : ((T : ℝ)+4)*Real.log (Z*B) ≤ B*V) :
    ∃ e : ℕ → ℝ, H ≤ e 0 ∧ (∀ j, H+(1+r*B)*e j+C ≤ e (j+1)) ∧
      ∀ j ≤ T, B*e j ≤ δ/8 ∧ r*e j ≤ D/4 := by
  let A := 2+r*B
  let W := Z*B
  let e := fun j : ℕ => (H+C)*A^j
  have hBp : 0 < B := by linarith
  have hZp : 0 < Z := by linarith
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [mul_le_mul_of_nonneg_left hB hZp.le]
  have hWp : 0 < W := by linarith
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg hr hBp.le]
  have hAW : A ≤ W := by dsimp [A,W]; nlinarith [mul_le_mul_of_nonneg_right hcard hBp.le]
  have hWZ : Z ≤ W := by dsimp [W]; nlinarith [mul_le_mul_of_nonneg_left hB hZp.le]
  have hwb : B ≤ W := by dsimp [W]; nlinarith [mul_le_mul_of_nonneg_right hZ hBp.le]
  have hd : Real.exp (B*V) ≥ W^(T+4) := by
    calc
      W^(T+4) = Real.exp (((T : ℝ)+4)*Real.log W) := by
        have hh := Real.exp_nat_mul (Real.log W) (T+4)
        rw [Real.exp_log hWp] at hh
        simpa using hh.symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hbase : (H+C)*W^(T+4) ≤ r+1 := by
    have h := he
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at h
    exact (mul_le_mul_of_nonneg_left hd (add_nonneg hH hC)).trans h
  refine ⟨e,by simpa [e] using hC,fun j => ?_,fun j hj => ?_⟩
  · change H+(1+r*B)*((H+C)*A^j)+C ≤ (H+C)*A^(j+1)
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ A^j from one_le_pow₀ hA) (add_nonneg hH hC)
    dsimp only [A] at hh ⊢
    nlinarith only [hh]
  · have hpow : A^j ≤ W^T := (pow_le_pow_left₀ (by linarith) hAW j).trans
      (pow_le_pow_right₀ hW hj)
    have he' : e j*W^4 ≤ W := by
      calc
        _ ≤ ((H+C)*W^T)*W^4 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (add_nonneg hH hC)) (by positivity)
        _ = (H+C)*W^(T+4) := by rw [pow_add]; ring
        _ ≤ r+1 := hbase
        _ ≤ _ := by linarith
    have he0 : 0 ≤ e j := mul_nonneg (add_nonneg hH hC) (pow_nonneg (by linarith) _)
    have he1 : e j*W^2 ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hWp).mp
      have hh := pow_le_pow_right₀ hW (show 3 ≤ 4 by decide)
      nlinarith only [he',mul_le_mul_of_nonneg_left hh he0]
    have hbd : B*e j*Z ≤ 1 := by
      have hsq : W ≤ W^2 := by nlinarith [mul_le_mul_of_nonneg_left hW hWp.le]
      have hh := (mul_le_mul_of_nonneg_left hsq he0).trans he1
      dsimp only [W] at hh; linarith
    have hrd : r*e j*Z ≤ 1 := by
      have hx : r*Z ≤ W^2 := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : r ≤ W) hZp.le,
        mul_le_mul_of_nonneg_left hWZ hWp.le]
      nlinarith [mul_le_mul_of_nonneg_left hx he0]
    constructor
    · apply (mul_le_mul_iff_left₀ hZp).mp
      nlinarith only [hbd,hδ]
    · apply (mul_le_mul_iff_left₀ hZp).mp
      nlinarith only [hrd,hD]

lemma cumulative_errors {B Z V C H δ D r : ℝ} (T : ℕ)
    (hB : 1 ≤ B) (hZ : 2 ≤ Z) (hr : 0 ≤ r) (hcard : r+2 ≤ Z)
    (hδ : 8 ≤ δ*Z) (hD : 4 ≤ D*Z) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (he : H+C ≤ (r+1)*Real.exp (-(B*V)))
    (hlog : ((T : ℝ)+4)*Real.log (Z*B) ≤ B*V) :
    ∃ e : ℕ → ℝ, 0 ≤ e 0 ∧ (∀ j, H+(1+r*B)*e j+C ≤ e (j+1)) ∧
      ∀ j ≤ T, B*e j ≤ δ/8 ∧ r*e j ≤ D/4 := by
  obtain ⟨e,h,hs,hb⟩ := initialized_errors T hB hZ hr hcard hδ hD hH hC he hlog
  exact ⟨e,hH.trans h,hs,hb⟩

end LongTails.Proofs.SeparableLogisticShadowScale
