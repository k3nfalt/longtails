import LongTails.Algorithms.PointwiseHessianSosp
import LongTails.Proofs.HessianModelFlowDescent

namespace LongTails.Proofs.PointwiseSospEscape

open LongTails.Setups.PointwiseHessianSosp LongTails.Algorithms.PointwiseHessianSosp
open scoped RealInnerProductSpace

variable {p : Params}

lemma defect_bound (H : Point p →L[ℝ] Point p) :
    BddAbove (insert 0 {z : ℝ | ∃ v : Point p, ‖v‖ = 1 ∧ z = -⟪v, H v⟫}) := by
  refine ⟨‖H‖, ?_⟩
  rintro z (rfl | ⟨v, hv, rfl⟩)
  · exact norm_nonneg _
  · exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by
      simpa [hv] using H.le_opNorm v))

lemma defect_nonneg (H : Point p →L[ℝ] Point p) : 0 ≤ defect (p := p) H :=
  le_csSup (defect_bound H) (Set.mem_insert _ _)

lemma defect_ge (H : Point p →L[ℝ] Point p) (v : Point p) (hv : ‖v‖ = 1) :
    -⟪v, H v⟫ ≤ defect (p := p) H :=
  le_csSup (defect_bound H) (Or.inr ⟨v, hv, rfl⟩)

lemma scale_pos (hp : regular p) : 0 < scale p := by
  obtain ⟨h₀, h₁, hs, _, _, hd⟩ := hp
  unfold scale
  rcases h₀.eq_or_lt with h | h
  · have : 0 < p.L₁ := by linarith
    positivity
  · positivity

lemma scale_sq (hp : regular p) : p.L₁ * p.δ ^ 2 ≤ scale p ^ 2 := by
  have h := mul_nonneg (Real.sqrt_nonneg p.L₁) hp.2.2.2.2.2.le
  rw [← Real.sq_sqrt hp.2.1, ← mul_pow]
  exact pow_le_pow_left₀ h (le_add_of_nonneg_left hp.1) _

lemma radius_pos (hp : regular p) : 0 < radius p :=
  div_pos hp.2.2.2.2.2 (mul_pos (by norm_num) (scale_pos hp))

lemma radius_eq (hp : regular p) : 1000 * scale p * radius p = p.δ :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (scale_pos hp)).ne'

lemma cap (hp : regular p) : p.L₁ * radius p ^ 2 ≤ 1 / 10000 := by
  have h := scale_pos hp
  unfold radius
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [scale_sq hp]

lemma tuning (hp : regular p) {t : ℝ} (ht : t ≤ p.δ ^ 2 / scale p) :
    p.L₀ + p.L₁ * t ≤ 2 * scale p := by
  have hb := scale_pos hp
  have h₁ : p.L₁ * t ≤ scale p := by
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp ht) hp.2.1, scale_sq hp]
  have h₀ : p.L₀ ≤ scale p :=
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hp.2.2.2.2.2.le)
  linarith

lemma flow_valid (hp : regular p) :
    LongTails.Setups.PointwiseHessianStationarity.broadSpec.valid (flow p) := by
  have h := scale_pos hp
  obtain ⟨h₀, h₁, hs, hΔ, he, hd⟩ := hp
  exact ⟨h₀, h₁, hs, hΔ, le_rfl, lt_min he (div_pos (by positivity) h)⟩

lemma witness (hp : regular p) {H : Point p →L[ℝ] Point p}
    (hn : ¬defect (p := p) H ≤ p.δ) :
    ∃ v : Point p, ‖v‖ = 1 ∧ ⟪v, H v⟫ < -p.δ := by
  by_contra! hh
  apply hn
  apply csSup_le (Set.insert_nonempty _ _)
  rintro z (rfl | ⟨v, hv, rfl⟩)
  · exact hp.2.2.2.2.2.le
  · linarith [hh v hv]

lemma escape_certificate (hp : regular p) (g : Point p) (H : Point p →L[ℝ] Point p)
    (hsym : ∀ x y, ⟪x, H y⟫ = ⟪H x, y⟫)
    (hn : ¬defect (p := p) H ≤ p.δ) :
    ∃ μ, certificate p g H (escape p g H) μ := by
  have hr := radius_pos hp
  obtain ⟨s, hs, hm⟩ := CappedCubicModel.model_exists_min H g 0 (200 * scale p) hr
  have hsρ : ‖s‖ ≤ radius p := by simpa using hs
  obtain ⟨μ, hμ, heq, hcap⟩ := CappedCubicModel.multiplier_of_min_ball hr hsρ
    (CappedCubicModel.model_hasFDerivAt H g 0 (200 * scale p) s hsym) hm
  have hstat : g + H s + (2 * 0 + 200 * scale p * ‖s‖ + μ) • s = 0 := by
    convert heq using 1
    module
  have hs0 : s ≠ 0 := by
    rintro rfl
    have hg : g = 0 := by simpa using hstat
    obtain ⟨v, hv, hvH⟩ := witness hp hn
    have hmin := hm (show radius p • v ∈ Metric.closedBall (0 : Point p) (radius p) by
      simp [norm_smul, hv, abs_of_pos hr])
    change CappedCubicModel.model H g 0 (200 * scale p) 0 ≤
      CappedCubicModel.model H g 0 (200 * scale p) (radius p • v) at hmin
    simp only [CappedCubicModel.model, hg, map_zero, inner_zero_left, norm_zero, map_smul,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      hv] at hmin
    nlinarith only [hmin, mul_lt_mul_of_pos_left hvH (sq_pos_of_pos hr),
      congrArg (fun a => a * radius p ^ 2) (radius_eq hp),
      mul_pos hp.2.2.2.2.2 (sq_pos_of_pos hr)]
  have hpsd := CappedCubicModel.model_psd_of_stationarity H g s 0 (200 * scale p) μ
    (radius p) hs0 hsρ hsym hm hstat
  have hex : ∃ s, ∃ μ, certificate p g H s μ :=
    ⟨s, μ, hsρ, hμ, by simpa using hstat, hcap, by simpa using hpsd⟩
  rw [escape, dite_eq_left hex]
  exact hex.choose_spec

lemma escape_descent (hp : regular p) {f : Point p → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖)
    (x : Point p) (hg : ‖gradient f x‖ ≤ tolerance p)
    (hn : ¬defect (p := p) (fderiv ℝ (gradient f) x) ≤ p.δ) :
    f (x + escape p (gradient f x) (fderiv ℝ (gradient f) x)) +
      p.δ ^ 3 / (4000000 * scale p ^ 2) ≤ f x := by
  let H := fderiv ℝ (gradient f) x
  let s := escape p (gradient f x) H
  have hsym := OracleTemplate.NonlinearTemporalDiscrepancy.hessian_symmetric
    (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) x
  obtain ⟨μ, hs, hμ, hstat, hc, hpsd⟩ := escape_certificate hp (gradient f x) H
    (fun u v => (hsym u v).symm) hn
  obtain ⟨v, hv, hvH⟩ := witness hp hn
  have hvp := hpsd v
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv] at hvp
  have hb := scale_pos hp
  have hd := hp.2.2.2.2.2
  have hμ' : 3 * p.δ / 4 ≤ μ := by
    change ⟪v, H v⟫ < -p.δ at hvH
    nlinarith only [hvp, hvH, radius_eq hp, hd, mul_le_mul_of_nonneg_left hs hb.le]
  have he : ‖s‖ = radius p :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by linarith))
  obtain ⟨hF, hG, hA⟩ := GradientDependentLocal.derivative_chain hf
  have hh := (GradientDependentLocal.step_estimates hF hG hA hp.1 hp.2.1 hT x s H
    (δ := 0) (σ := 200 * scale p) le_rfl (by positivity) hμ
    (by rw [he]; exact cap hp)
    (by linarith [tuning hp (hg.trans (min_le_right _ _))]) (by simp [H])
    (by simpa using hstat) (by simpa using hpsd s)).2
  have heq : p.δ ^ 3 / (4000000 * scale p ^ 2) = p.δ * radius p ^ 2 / 4 := by
    unfold radius
    field_simp
    ring
  change f (x + s) + _ ≤ _
  rw [heq]
  rw [he] at hh
  nlinarith only [hh, mul_le_mul_of_nonneg_right hμ' (sq_nonneg (radius p)),
    mul_nonneg hb.le (pow_nonneg (radius_pos hp).le 3)]

end LongTails.Proofs.PointwiseSospEscape
