import LongTails.Proofs.GaussNewtonDualInverse
import LongTails.Proofs.GaussNewtonThreeSquaresPL

open Set
open scoped RealInnerProductSpace Topology

namespace LongTails.Proofs.GaussNewtonDualRates

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma squaredModel_first_order (F : E → Y) (J : E → E →L[ℝ] Y) (lam : ℝ) (x h : E)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    (J x).adjoint (F x + J x h) + lam • h = 0 := by
  have hlin0 : HasFDerivAt (fun v : E ↦ F x + J x v) (J x) h :=
    (J x).hasFDerivAt.const_add (F x)
  have hlin := hlin0.norm_sq
  have hquad := (hasFDerivAt_id h).norm_sq.const_mul lam
  have hd := hlin.add hquad
  have heq := (hh.isLocalMin (by simp : univ ∈ 𝓝 h)).hasFDerivAt_eq_zero hd
  apply ext_inner_right ℝ
  intro v
  have hv := DFunLike.congr_fun heq v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, nsmul_eq_mul, id_eq, zero_apply] at hv
  norm_num at hv
  rw [inner_add_left, real_inner_smul_left, inner_zero_left,
    ContinuousLinearMap.adjoint_inner_left]
  linarith

lemma squaredModel_energy (F : E → Y) (J : E → E →L[ℝ] Y) (lam : ℝ) (x h : E)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    GaussNewtonThreeSquaresPL.squaredModel F J lam x h = ⟪F x + J x h, F x⟫ := by
  have hn := squaredModel_first_order F J lam x h hh
  have he := congrArg (fun v : E ↦ ⟪v, h⟫) hn
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left, ContinuousLinearMap.adjoint_inner_left] at he
  have hi : ⟪F x + J x h, F x + J x h⟫ =
      ⟪F x + J x h, F x⟫ + ⟪F x + J x h, J x h⟫ := inner_add_right _ _ _
  rw [real_inner_self_eq_norm_sq] at hi
  unfold GaussNewtonThreeSquaresPL.squaredModel
  linarith

lemma squaredModel_dual_linearization (F : E → Y) (J : E → E →L[ℝ] Y) {σ lam : ℝ}
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (x h : E)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖F x + J x h‖ ≤ lam * ‖F x‖ / (σ ^ 2 + lam) := by
  have hn := squaredModel_first_order F J lam x h hh
  have hnormal : (J x).adjoint (F x + J x h) = -(lam • h) :=
    add_eq_zero_iff_eq_neg.mp hn
  have hd := hdual (F x + J x h)
  rw [hnormal, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam] at hd
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hd
  have he := squaredModel_energy F J lam x h hh
  have hcauchy := real_inner_le_norm (F x + J x h) (F x)
  have heupper : GaussNewtonThreeSquaresPL.squaredModel F J lam x h ≤
      ‖F x + J x h‖ * ‖F x‖ := by rw [he]; exact hcauchy
  have hscaled := mul_le_mul_of_nonneg_left heupper hlam
  unfold GaussNewtonThreeSquaresPL.squaredModel at hscaled
  have hden : 0 < σ ^ 2 + lam := by positivity
  by_cases hz : ‖F x + J x h‖ = 0
  · rw [hz]
    positivity
  · have hlpos : 0 < ‖F x + J x h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (le_div_iff₀ hden).mpr
    have hprod : (‖F x + J x h‖ * (σ ^ 2 + lam)) * ‖F x + J x h‖ ≤
        (lam * ‖F x‖) * ‖F x + J x h‖ := by nlinarith
    exact (mul_le_mul_iff_left₀ hlpos).mp hprod

lemma squaredModel_dual_value (F : E → Y) (J : E → E →L[ℝ] Y) {σ lam : ℝ}
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (x h : E)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    GaussNewtonThreeSquaresPL.squaredModel F J lam x h ≤ lam * ‖F x‖ ^ 2 / (σ ^ 2 + lam) := by
  have he := squaredModel_energy F J lam x h hh
  have hb := squaredModel_dual_linearization F J hσ hlam x h hdual hh
  calc
    _ = ⟪F x + J x h, F x⟫ := he
    _ ≤ ‖F x + J x h‖ * ‖F x‖ := real_inner_le_norm _ _
    _ ≤ (lam * ‖F x‖ / (σ ^ 2 + lam)) * ‖F x‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by ring

lemma squaredModel_dual_step (F : E → Y) (J : E → E →L[ℝ] Y) {σ lam : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (x h : E)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖h‖ ≤ ‖F x‖ / σ := by
  obtain ⟨v, hv, hvnorm⟩ := GaussNewtonDualInverse.dual_preimage (J x) hσ hdual (-F x)
  rw [norm_neg] at hvnorm
  have hm : GaussNewtonThreeSquaresPL.squaredModel F J lam x h ≤
      GaussNewtonThreeSquaresPL.squaredModel F J lam x v := hh (mem_univ v)
  have heq : F x + J x v = 0 := by rw [hv]; abel
  unfold GaussNewtonThreeSquaresPL.squaredModel at hm
  rw [heq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hm
  have hv2 := (sq_le_sq₀ (norm_nonneg v) (by positivity)).mpr hvnorm
  have hscaled := mul_le_mul_of_nonneg_left hv2 hlam.le
  have hcancel : lam * ‖h‖ ^ 2 ≤ lam * (‖F x‖ / σ) ^ 2 := by
    nlinarith [sq_nonneg ‖F x + J x h‖]
  have hsq := (mul_le_mul_iff_right₀ hlam).mp hcancel
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma dual_taylor_rate (F : E → Y) (J : E → E →L[ℝ] Y) {L σ lam : ℝ}
    (hL : 0 ≤ L) (hσ : 0 < σ) (hlam : 0 < lam)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤ lam * ‖F x‖ / (σ ^ 2 + lam) + L * ‖F x‖ ^ 2 / (2 * σ ^ 2) := by
  have hlin := squaredModel_dual_linearization F J hσ hlam.le x h hdual hh
  have hstep := squaredModel_dual_step F J hσ hlam x h hdual hh
  have hstep2 := (sq_le_sq₀ (norm_nonneg h) (by positivity)).mpr hstep
  have hmajor := GaussNewtonMajorization.norm_majorization F J hL hF hJ x h
  calc
    _ ≤ ‖F x + J x h‖ + L / 2 * ‖h‖ ^ 2 := hmajor
    _ ≤ lam * ‖F x‖ / (σ ^ 2 + lam) + L / 2 * (‖F x‖ / σ) ^ 2 :=
      add_le_add hlin (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = _ := by ring

lemma dual_majorant_rate (F : E → Y) (J : E → E →L[ℝ] Y) {L σ lam : ℝ}
    (hL : 0 ≤ L) (hσ : 0 < σ)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlam : L * ‖F x‖ ≤ lam)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤ ‖F x‖ - σ ^ 2 * ‖F x‖ / (2 * (σ ^ 2 + lam)) := by
  have hlam0 : 0 ≤ lam := (mul_nonneg hL hr.le).trans hlam
  have hm := squaredModel_dual_value F J hσ hlam0 x h hdual hh
  have hmajor := GaussNewtonThreeSquaresPL.upperModel_majorization F J hL hF hJ x h hr hlam
  have hupper : GaussNewtonThreeSquaresPL.upperModel F J lam x h ≤
      (‖F x‖ ^ 2 + lam * ‖F x‖ ^ 2 / (σ ^ 2 + lam)) / (2 * ‖F x‖) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl hm) (by positivity)
  have hden : σ ^ 2 + lam ≠ 0 := ne_of_gt (by positivity)
  have heq : (‖F x‖ ^ 2 + lam * ‖F x‖ ^ 2 / (σ ^ 2 + lam)) / (2 * ‖F x‖) =
      ‖F x‖ - σ ^ 2 * ‖F x‖ / (2 * (σ ^ 2 + lam)) := by
    field_simp
    ring
  exact hmajor.trans (hupper.trans_eq heq)

lemma regularization_ratio_mono {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (s + a) ≤ b / (s + b) := by
  apply (div_le_div_iff₀ (by positivity : 0 < s + a) (by linarith : 0 < s + b)).mpr
  nlinarith

lemma dual_damping_rates (F : E → Y) (J : E → E →L[ℝ] Y) {L σ C lam : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlamlo : L * ‖F x‖ ≤ lam)
    (hlamhi : lam ≤ C * L * ‖F x‖)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤ ‖F x‖ - σ ^ 2 * ‖F x‖ / (2 * (σ ^ 2 + C * L * ‖F x‖)) ∧
      ‖F (x + h)‖ ≤ C * L * ‖F x‖ ^ 2 / (σ ^ 2 + C * L * ‖F x‖) +
        L * ‖F x‖ ^ 2 / (2 * σ ^ 2) := by
  have hlam : 0 < lam := (mul_pos hL hr).trans_le hlamlo
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  constructor
  · have hb := dual_majorant_rate F J hL.le hσ hF hJ x h hr hlamlo hdual hh
    have hfrac : σ ^ 2 * ‖F x‖ / (2 * (σ ^ 2 + C * L * ‖F x‖)) ≤
        σ ^ 2 * ‖F x‖ / (2 * (σ ^ 2 + lam)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  · have hb := dual_taylor_rate F J hL.le hσ hlam hF hJ x h hdual hh
    have hm := regularization_ratio_mono (sq_pos_of_pos hσ) hlam.le hlamhi
    have hscaled := mul_le_mul_of_nonneg_right hm hr.le
    have hfrac : lam * ‖F x‖ / (σ ^ 2 + lam) ≤
        C * L * ‖F x‖ ^ 2 / (σ ^ 2 + C * L * ‖F x‖) := by
      convert hscaled using 1 <;> ring
    linarith

lemma dual_damping_quadratic (F : E → Y) (J : E → E →L[ℝ] Y) {L σ C lam : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlamlo : L * ‖F x‖ ≤ lam)
    (hlamhi : lam ≤ C * L * ‖F x‖)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤ (C + 1 / 2) * L / σ ^ 2 * ‖F x‖ ^ 2 := by
  have hb := (dual_damping_rates F J hL hσ hC hF hJ x h hr hlamlo hlamhi hdual hh).2
  have hC0 : 0 ≤ C := by linarith
  have hfrac : C * L * ‖F x‖ ^ 2 / (σ ^ 2 + C * L * ‖F x‖) ≤
      C * L * ‖F x‖ ^ 2 / σ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ C * L * ‖F x‖ ^ 2 / σ ^ 2 + L * ‖F x‖ ^ 2 / (2 * σ ^ 2) := by linarith
    _ = _ := by ring

lemma dual_damping_scaled (F : E → Y) (J : E → E →L[ℝ] Y) {L σ C lam : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlamlo : L * ‖F x‖ ≤ lam)
    (hlamhi : lam ≤ C * L * ‖F x‖)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    L * ‖F (x + h)‖ / σ ^ 2 ≤
        L * ‖F x‖ / σ ^ 2 - (L * ‖F x‖ / σ ^ 2) / (2 * (1 + C * (L * ‖F x‖ / σ ^ 2))) ∧
      L * ‖F (x + h)‖ / σ ^ 2 ≤
        C * (L * ‖F x‖ / σ ^ 2) ^ 2 / (1 + C * (L * ‖F x‖ / σ ^ 2)) +
          (L * ‖F x‖ / σ ^ 2) ^ 2 / 2 := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hd : σ ^ 2 + C * L * ‖F x‖ ≠ 0 := ne_of_gt (by positivity)
  have hd' : 1 + C * (L * ‖F x‖ / σ ^ 2) ≠ 0 := ne_of_gt (by positivity)
  obtain ⟨hg, hl⟩ := dual_damping_rates F J hL hσ hC hF hJ x h hr hlamlo hlamhi hdual hh
  constructor
  · have hm := mul_le_mul_of_nonneg_left hg (show 0 ≤ L / σ ^ 2 by positivity)
    convert hm using 1 <;> field_simp
  · have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ L / σ ^ 2 by positivity)
    convert hm using 1 <;> field_simp

lemma dual_quadratic_of_upper_damping (F : E → Y) (J : E → E →L[ℝ] Y)
    {L σ C lam : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ) (_hC : 0 ≤ C) (hlam : 0 < lam)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hlamhi : lam ≤ C * L * ‖F x‖)
    (hdual : ∀ y : Y, σ * ‖y‖ ≤ ‖(J x).adjoint y‖)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤ (C + 1 / 2) * L / σ ^ 2 * ‖F x‖ ^ 2 := by
  have hb := dual_taylor_rate F J hL hσ hlam hF hJ x h hdual hh
  have hfrac : lam * ‖F x‖ / (σ ^ 2 + lam) ≤ lam * ‖F x‖ / σ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hcoef := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlamhi (norm_nonneg (F x))) (sq_nonneg σ)
  have hlin : lam * ‖F x‖ / σ ^ 2 ≤ C * L * ‖F x‖ ^ 2 / σ ^ 2 := by
    convert hcoef using 1
    ring
  calc
    _ ≤ C * L * ‖F x‖ ^ 2 / σ ^ 2 + L * ‖F x‖ ^ 2 / (2 * σ ^ 2) := by linarith
    _ = _ := by ring

end LongTails.Proofs.GaussNewtonDualRates
