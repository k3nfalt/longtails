import LongTails.Proofs.PointwiseSospInformation
import LongTails.Proofs.PointwiseSospEscape

namespace LongTails.Proofs.PointwiseSospInstance

open LongTails.Setups.PointwiseHessianSosp PointwiseSospEscape PointwiseSospSimulation
open PointwiseSospLocalized PointwiseSospInformation
open RelativeHessianSimulation (axes axes_orthonormal)
open FiniteSumNondualLowerAveraging FiniteSumNondualLowerBound MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

variable {m d : ℕ} {a β R : ℝ} {p : Params}

noncomputable def scaled (a β R : ℝ) (π : Fin (m + 1) ↪ Fin d) (x : Vec d) : ℝ :=
  a * value R (axes π) (β • x)

lemma scaled_smooth (a β R : ℝ) (π : Fin (m + 1) ↪ Fin d) :
    ContDiff ℝ 3 (scaled a β R π) := by
  apply contDiff_const.mul
  exact (smooth _ _).comp (by fun_prop)

lemma growth (hp : regular p) (ha : 0 < a) (hb : 0 < β)
    (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R)
    (hcase : 2 ^ 154 * a * β ^ 3 ≤ p.L₀ ∨ 2 ^ 160 * β ^ 2 ≤ p.L₁)
    (π : Fin (m + 1) ↪ Fin p.d) (x : Point p) :
    ‖fderiv ℝ (fderiv ℝ (gradient (scaled a β R π))) x‖ ≤
      p.L₀ + p.L₁ * ‖gradient (scaled a β R π) x‖ := by
  have hv := axes_orthonormal π
  have hf := smooth R (axes π)
  have hc : 0 ≤ a * β ^ 3 := by positivity
  have h := ThirdOrderAffineCalculus.norm_smul_tensor_le (a * β ^ 3)
    (fderiv ℝ (fderiv ℝ (gradient (value R (axes π)))) (β • x))
  rw [abs_of_nonneg hc] at h
  unfold scaled
  rw [ThirdOrderAffineCalculus.scale_third hf]
  apply h.trans
  rcases hcase with h₀ | h₁
  · apply (mul_le_mul_of_nonneg_left (absolute hr hv (β • x)) hc).trans
    apply le_add_of_le_of_nonneg _ (mul_nonneg hp.2.1 (norm_nonneg _))
    linarith only [h₀]
  apply (mul_le_mul_of_nonneg_left (relative hr hv (β • x)) hc).trans
  apply le_add_of_nonneg_of_le hp.1
  rw [ThirdOrderAffineCalculus.scale_gradient hf, norm_smul,
    Real.norm_of_nonneg (mul_pos ha hb).le]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  exact le_of_eq (by ring)

lemma admissible (hp : regular p) (ha : 0 < a) (hb : 0 < β)
    (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R)
    (hcase : 2 ^ 154 * a * β ^ 3 ≤ p.L₀ ∨ 2 ^ 160 * β ^ 2 ≤ p.L₁)
    (hg : a * (2 ^ 77 * (m + 1 : ℕ)) ≤ p.Δ)
    (π : Fin (m + 1) ↪ Fin p.d) :
    spec.admissible p (scaled a β R π) (oracle a β R π) := by
  refine ⟨scaled_smooth _ _ _ _, growth hp ha hb hr hcase π, ?_, ?_⟩
  · intro x
    unfold scaled
    rw [smul_zero, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (gap R (axes π) (β • x)) ha.le).trans hg
  intro history seed x
  change RelativeHessianScaling.scaleReply a β
    (RelativeHessianOracle.jet (value R (axes π)) (β • x)) = _
  unfold RelativeHessianScaling.scaleReply RelativeHessianOracle.jet scaled
  rw [ThirdOrderAffineCalculus.scale_gradient (smooth _ _),
    ThirdOrderAffineCalculus.scale_hessian (smooth _ _)]

noncomputable def loss (p : Params) (f : Point p → ℝ) (x : Point p) : ℝ :=
  ‖gradient f x‖ / p.ε + defect (p := p) (fderiv ℝ (gradient f) x) / p.δ

lemma loss_large (hp : regular p) (ha : 0 < a) (hb : 0 < β)
    (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R)
    (hcurv : a * β ^ 2 = 4 * p.δ) (hfar : 4 * p.ε ≤ a * β * (R / 2))
    (π : Fin (m + 1) ↪ Fin p.d) (x : Point p)
    (hh : ‖β • x‖ ≤ R → ∃ i, |⟪axes π i, β • x⟫| ≤ 13 / 20) :
    4 ≤ loss p (scaled a β R π) x := by
  have hv := axes_orthonormal π
  have he := hp.2.2.2.2.1
  have hd := hp.2.2.2.2.2
  unfold loss
  by_cases hx : ‖β • x‖ ≤ R
  · obtain ⟨w,hw,hv'⟩ := hidden hr hv _ hx (hh hx)
    apply le_add_of_nonneg_of_le (by positivity)
    apply (le_div_iff₀ hd).mpr
    apply le_trans _ (defect_ge (p := p) _ w hw)
    unfold scaled
    rw [ThirdOrderAffineCalculus.scale_hessian (smooth _ _), smul_apply,
      real_inner_comm, real_inner_smul_left, hcurv]
    nlinarith only [mul_le_mul_of_nonneg_left hv' hd.le]
  apply le_add_of_le_of_nonneg _ (div_nonneg (defect_nonneg (p := p) _) hd.le)
  apply (le_div_iff₀ he).mpr
  unfold scaled
  rw [ThirdOrderAffineCalculus.scale_gradient (smooth _ _), norm_smul,
    Real.norm_of_nonneg (mul_pos ha hb).le]
  exact hfar.trans (mul_le_mul_of_nonneg_left (outside hr hv _ (le_of_not_ge hx)) (mul_pos ha hb).le)

lemma failure (hp : regular p) (ha : 0 < a) (hb : 0 < β)
    (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R)
    (hcurv : a * β ^ 2 = 4 * p.δ) (hfar : 4 * p.ε ≤ a * β * (R / 2))
    (A : Policy p.d) (P : ProbabilityMeasure (A.Seed × (ℕ → Unit))) (T : ℕ) (hT : T < m)
    (D : ℝ) (hD : 0 < D) (hd : D + (m + 1 : ℕ) ≤ p.d)
    (hsize : 4 * (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * R) ^ 2 / (1 / 20) ^ 2) ≤ D) :
    ∃ w : CoordinateWords p.d m, ¬ spec.successful p (scaled a β R (coordinateEmbedding w))
      (fun ω : A.Seed × (ℕ → Unit) =>
        execute (oracle a β R (coordinateEmbedding w)) A (fun _ => T) ω.1 ω.2) P := by
  classical
  by_contra! h
  have hr' : 0 < R := lt_of_lt_of_le zero_lt_one (large hr)
  have hmd : m + 1 ≤ p.d := by
    have : ((m + 1 : ℕ) : ℝ) ≤ p.d := by linarith
    exact_mod_cast this
  let err := fun (ω : A.Seed × (ℕ → Unit)) (w : CoordinateWords p.d m) =>
    loss p (scaled a β R (coordinateEmbedding w))
      (execute (oracle a β R (coordinateEmbedding w)) A (fun _ => T) ω.1 ω.2)
  have hε := hp.2.2.2.2.1
  have hδ := hp.2.2.2.2.2
  apply some_failure P err (coordinateWords_card_pos p.d m hmd)
  · intro ω
    refine average (a := a) (β := β) hr' A ω.1 T hT D hD hd hsize _ ?_ ?_
    · intro w
      exact add_nonneg (div_nonneg (norm_nonneg _) hε.le)
        (div_nonneg (defect_nonneg (p := p) _) hδ.le)
    intro w hw
    exact loss_large hp ha hb hr hcurv hfar _ _
      (hidden_output hr' A ω.1 ω.2 T hT (coordinateEmbedding w) hw)
  · intro w
    obtain ⟨_,hg,_,hc,_⟩ := h w
    exact (hg.div_const p.ε).add (hc.div_const p.δ)
  intro w
  obtain ⟨_,hg,hg',hc,hc'⟩ := h w
  dsimp only [err, loss]
  rw [integral_add (hg.div_const p.ε) (hc.div_const p.δ), integral_div, integral_div]
  linarith [div_le_one_of_le₀ hg' hε.le, div_le_one_of_le₀ hc' hδ.le]

end LongTails.Proofs.PointwiseSospInstance
