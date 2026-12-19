import LongTails.Algorithms.PointwiseSaddle
import LongTails.Proofs.HessianModelFlowDescent
import LongTails.Proofs.RelativeCurvatureSpectrum
import LongTails.Proofs.HessianLipschitzModel

namespace LongTails.Proofs.PointwiseSaddleEscape

open LongTails.Setups.PointwiseSaddle LongTails.Algorithms.PointwiseSaddle
open scoped RealInnerProductSpace

variable {p : Params}

lemma scale_pos (hp : positive p) : 0 < scale p := by
  obtain ⟨h₀, h₁, hsum, _, _, hδ⟩ := hp
  unfold scale
  rcases lt_or_eq_of_le h₁ with h | h
  · positivity
  · have : 0 < p.L₀ := by linarith
    positivity

lemma radius_pos (hp : positive p) : 0 < radius p := by
  have := scale_pos hp
  unfold radius
  positivity

lemma flow_valid (hp : positive p) :
    LongTails.Setups.PointwiseHessianStationarity.broadSpec.valid (flow p) := by
  have hM := scale_pos hp
  obtain ⟨h₀, h₁, hsum, hΔ, hε, hδ⟩ := hp
  exact ⟨h₀, h₁, hsum, hΔ, le_rfl, lt_min hε (div_pos hδ hM)⟩

lemma eigenstep (hp : positive p) {H : Point p →L[ℝ] Point p}
    (hH : H.toLinearMap.IsSymmetric) (g : Point p)
    (v : Point p) (hv : ⟪v, H v⟫ < -p.δ * ‖v‖ ^ 2) : ∃ s, escape p g H s := by
  obtain ⟨i, hi⟩ := RelativeCurvatureSpectrum.negative_eigenvalue H hH v hv
  let u := hH.eigenvectorBasis rfl i
  let a := hH.eigenvalues rfl i
  have hn : ‖u‖ = 1 := (hH.eigenvectorBasis rfl).norm_eq_one i
  have he : H u = a • u := hH.apply_eigenvectorBasis rfl i
  have hr := radius_pos hp
  have aux (t : ℝ) (ht : |t| = radius p) (hs : t * ⟪g, u⟫ ≤ 0) :
      escape p g H (t • u) := by
    refine ⟨by simp [norm_smul, hn, Real.norm_eq_abs, ht], by rwa [real_inner_smul_right],
      -a, by unfold a; linarith, ?_⟩
    rw [map_smul, he, neg_neg, smul_comm]
  rcases le_total ⟪g, u⟫ 0 with h | h
  · exact ⟨_, aux (radius p) (abs_of_pos hr) (mul_nonpos_of_nonneg_of_nonpos hr.le h)⟩
  · exact ⟨_, aux (-radius p) (by rw [abs_neg, abs_of_pos hr])
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)⟩

lemma small_radius (hp : positive p) :
    p.L₀ * radius p ≤ p.δ / 64 ∧ p.L₁ * radius p ^ 2 ≤ 1 / 4096 ∧
    p.L₁ * tolerance p * radius p ≤ p.δ / 64 := by
  have hM := scale_pos hp
  have hr := radius_pos hp
  obtain ⟨h₀, h₁, _, _, hε, hδ⟩ := hp
  have he : scale p * radius p = 1 / 64 := by unfold radius; field_simp
  have ha : p.L₀ ≤ scale p * p.δ := (div_le_iff₀ hδ).mp
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hb : p.L₁ ≤ scale p ^ 2 := by
    have hh : Real.sqrt p.L₁ ≤ scale p := le_add_of_nonneg_left (div_nonneg h₀ hδ.le)
    simpa only [Real.sq_sqrt h₁] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  have hτ : tolerance p * scale p ≤ p.δ := (le_div_iff₀ hM).mp (min_le_right _ _)
  have hτ₀ : 0 ≤ tolerance p := (lt_min hε (div_pos hδ hM)).le
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right ha hr.le, congrArg (p.δ * ·) he]
  · nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (radius p)),
      congrArg (fun x : ℝ => x ^ 2) he]
  · calc
      _ ≤ scale p ^ 2 * tolerance p * radius p := by gcongr
      _ = tolerance p * scale p * (scale p * radius p) := by ring
      _ ≤ p.δ / 64 := by rw [he]; linarith

private lemma remainder {L B g h r a δ : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (ha : δ < a) (hδ : 0 < δ)
    (hc : B * r ^ 2 ≤ 1 / 4096) (hL : L * r ≤ δ / 64) (hg : B * g * r ≤ δ / 64)
    (hh : h ≤ g + a * r + 2 * (L + B * (g + h)) * r ^ 2) :
    2 * (L + B * (g + h)) * r ≤ a / 4 := by
  let D := (L + B * (g + h)) * r
  by_contra! hn
  rw [mul_assoc] at hn
  change a / 4 < 2 * D at hn
  have hD : 0 < D := by linarith
  have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg hB hr.le)
  have hv := mul_le_mul_of_nonneg_left hc (show 0 ≤ a + 2 * D by linarith)
  unfold D at *
  nlinarith only [hu, hv, hL, hg, ha, hδ, hn]

lemma escape_decrease (hp : positive p) {f : Point p → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖)
    (x s : Point p) (hg : ‖gradient f x‖ ≤ tolerance p)
    (hs : escape p (gradient f x) (fderiv ℝ (gradient f) x) s) :
    f (x + s) + p.δ * radius p ^ 2 / 4 ≤ f x := by
  obtain ⟨he, hsign, a, ha, hess⟩ := hs
  obtain ⟨hL, hc, hτ⟩ := small_radius hp
  have hr := radius_pos hp
  have hδ := hp.2.2.2.2.2
  have hB := hp.2.1
  obtain ⟨h₁, h₂, h₃⟩ := GradientDependentLocal.derivative_chain hf
  obtain ⟨_, hgrad, hval⟩ := GradientDependentLocal.local_models h₁ h₂ h₃ hp.1 hB hT x s
    (by rw [he]; linarith)
  rw [he, hess] at hgrad
  rw [he, hess, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at hval
  have hh := norm_le_norm_sub_add (gradient f (x + s) - gradient f x) ((-a) • s)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (hδ.trans ha), he] at hh
  have hb := remainder (L := p.L₀) (g := ‖gradient f x‖) (h := ‖gradient f (x + s)‖)
    hr hB ha hδ hc hL
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hB) hr.le).trans hτ)
    (by linarith [norm_le_norm_sub_add (gradient f (x + s)) (gradient f x)])
  nlinarith only [(abs_le.mp hval).2, hsign,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (radius p)),
    mul_le_mul_of_nonneg_right ha.le (sq_nonneg (radius p))]

end LongTails.Proofs.PointwiseSaddleEscape
