import LongTails.Proofs.MarkovOmissionCounting
import LongTails.Proofs.MixedNoiseSelectors

open Finset MeasureTheory
open scoped Classical

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ} [NeZero H]

noncomputable def correct (x y : E) (j : Fin H) : E :=
  y + (if j = 0 then (H : ℝ) else 0) • (x-y)

lemma correct_sum (x y : E) : ∑ j : Fin H, correct x y j = (H : ℝ) • x := by
  rw [show (fun j : Fin H => correct x y j) =
      (fun j => y + (if j = 0 then (H : ℝ) else 0) • (x-y)) from rfl]
  rw [sum_add_distrib, ← sum_smul, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  simp [smul_sub]

lemma correct_error (x y : E) (j : Fin H) :
    ‖correct x y j - x‖^2 ≤ (H : ℝ)^2 * ‖x-y‖^2 := by
  have h : (1 : ℝ) ≤ H := by exact_mod_cast (NeZero.one_le : 1 ≤ H)
  have he : correct x y j - x = ((if j = 0 then (H : ℝ) else 0) - 1) • (x-y) := by
    unfold correct
    rw [sub_smul, one_smul]
    abel
  rw [he, norm_smul, mul_pow, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  split <;> rw [abs_le] <;> constructor <;> linarith

variable {Z : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

noncomputable def uniform (Z : Type) [Fintype Z] [Nonempty Z] [MeasurableSpace Z] :
    ProbabilityMeasure Z := ⟨(PMF.uniformOfFintype Z).toMeasure, inferInstance⟩

omit [MeasurableSingletonClass Z] in
lemma uniform_eq : (uniform Z : Measure Z) = (PMF.uniformOfFintype Z).toMeasure := rfl

lemma correct_mean [CompleteSpace E] (x : E) (y : Z → E) :
    (∫ z, correct x (y z.1) z.2 ∂(uniform (Z × Fin H) : Measure (Z × Fin H))) = x := by
  rw [uniform_eq, integral_fintype Integrable.of_finite]
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← smul_sum,
    Fintype.sum_prod_type, correct_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, smul_smul,
    show ((Fintype.card Z : ℝ)*H)⁻¹ * H * Fintype.card Z = 1 by field_simp [NeZero.ne H], one_smul]

lemma correct_variance (x : E) (y : Z → E) (V : ℝ)
    (h : (H : ℝ)^2 * ∑ z, ‖x-y z‖^2 ≤ Fintype.card Z * V) :
    (∫ z, ‖correct x (y z.1) z.2 - x‖^2 ∂(uniform (Z × Fin H) : Measure (Z × Fin H))) ≤ V := by
  rw [uniform_eq]
  rw [OracleTemplate.MixedNoise.integral_uniform_finite, inv_mul_le_iff₀ (by positivity),
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
  apply le_trans (sum_le_sum (fun z _ => sum_le_sum (fun j _ => correct_error x (y z) j)))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H)]

variable {n d M D s : ℕ} (A : Layout d (n+1) M D) (w : Word (n+1) M D)

lemma mask_risk (hM : 0 < M) (c : Fin D) (x : Space d)
    (ht : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16)
    (δ : ℝ) (hδ : (n+1 : ℕ) * (4 * ((Real.sqrt M)⁻¹ * (s * 2)) *
        (32 * (n+1 : ℝ) + 1024 * (2 * radius n))) ≤ δ)
    (hs : 0 < s) (hr : (n+1 : ℕ) * (256 * (2 * radius n)^2) *
        (32 * (n+1 : ℝ))^2 ≤ (s : ℝ) * δ^2) :
    (∑ z : Fin s → Fin M, ‖force A w x - masked A w c x z‖^2) ≤
      Fintype.card (Fin s → Fin M) * (2 * δ^2) := by
  by_cases hx : ‖x‖ ≤ 2 * radius n
  · let F (z : Fin s → Fin M) := ∃ i, blocked A w c x z i
    let B := 32 * (n+1 : ℝ)
    have hc : (s : ℝ) * (∑ z, if F z then (1 : ℝ) else 0) ≤
        Fintype.card (Fin (n+1)) * (256 * (2 * radius n)^2 * Fintype.card (Fin s → Fin M)) := by
      refine any_count (fun i z => blocked A w c x z i) (s : ℝ) _ (by positivity) ?_
      intro i
      simpa [Fintype.card_subtype, ← sum_filter] using block_count (s := s) A w hM c x i hx ht
    have hterm (z : Fin s → Fin M) : ‖force A w x - masked A w c x z‖^2 ≤
        δ^2 + (if F z then (1 : ℝ) else 0) * B^2 := by
      simp only [masked, hx, true_and, F]
      split
      · rw [sub_zero, one_mul]
        exact (pow_le_pow_left₀ (norm_nonneg _) (force_bound A w x hx) 2).trans
          (le_add_of_nonneg_left (sq_nonneg δ))
      · rw [zero_mul, add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) ((force_change A w hM z c x hx).trans hδ) 2
    apply (sum_le_sum (fun z _ => hterm z)).trans
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [Fintype.card_fin] at hc
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg B)
    have h2 := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card (Fin s → Fin M)))
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < s)
    unfold B at *
    linarith
  · simp [masked, hx, force_outside A _ x (le_of_not_ge hx)]
    positivity

end LongTails.Proofs.MarkovOmission
