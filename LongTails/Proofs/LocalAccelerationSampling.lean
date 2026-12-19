import LongTails.Proofs.AdaptiveIID
import LongTails.Proofs.LocalAccelerationEnergy

open MeasureTheory ProbabilityTheory
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LocalAcceleration

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (ℕ → Ω)} [IsProbabilityMeasure P]

lemma split_iid (h : IID (fun i (ξ : ℕ → Ω) => ξ i) μ P) :
    MeasurePreserving (fun ξ : ℕ → Ω => (ξ 0, fun i => ξ (i+1))) P (μ.prod P) := by
  have hp : Measure.infinitePi (fun _ : ℕ => μ) = P := by
    simpa using h.stream_law.map_eq.symm
  have hh := h.prefix_tail_law 1
  rw [hp] at hh
  have he := ((measurePreserving_eval (fun _ : Fin 1 => μ) 0).prod
    (MeasurePreserving.id P)).comp hh
  simpa only [Function.comp_def, Prod.map, Function.eval, id_eq, Fin.val_zero, Nat.add_comm] using he

lemma stream_bound (h : IID (fun i (ξ : ℕ → Ω) => ξ i) μ P)
    {F : (ℕ → Ω) → ℝ} {B : Ω → ℝ}
    (hm : Measurable F) (hn : ∀ ξ, 0 ≤ F ξ) (hi : Integrable B μ)
    (hs : ∀ ω, Integrable (fun ξ => F (Stream'.cons ω ξ)) P ∧
      (∫ ξ, F (Stream'.cons ω ξ) ∂P) ≤ B ω) :
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ ∫ ω, B ω ∂μ := by
  let G := fun z : Ω × (ℕ → Ω) => F (Stream'.cons z.1 z.2)
  have hmG : Measurable G := by
    apply hm.comp
    refine Measurable.of_eval ?_
    rintro (_|n)
    · exact measurable_fst
    · exact (measurable_pi_apply n).comp measurable_snd
  have hint : Integrable (fun ω => ∫ ξ, ‖G (ω, ξ)‖ ∂P) μ := by
    apply hi.mono_nonneg hmG.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    · exact Filter.Eventually.of_forall (fun ω => by
        refine le_trans (le_of_eq (integral_congr_ae ?_)) (hs ω).2
        filter_upwards [] with ξ
        exact Real.norm_of_nonneg (hn _))
  have hG : Integrable G (μ.prod P) :=
    (integrable_prod_iff hmG.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun ω => (hs ω).1), hint⟩
  have hp := split_iid h
  have he : F = G ∘ (fun ξ : ℕ → Ω => (ξ 0, fun i => ξ (i+1))) := by
    funext ξ
    apply congrArg F
    funext i
    cases i <;> rfl
  rw [he]
  refine ⟨hp.integrable_comp_of_integrable hG, ?_⟩
  rw [Function.comp_def, ← integral_map hp.measurable.aemeasurable hmG.aestronglyMeasurable, hp.map_eq,
    integral_prod G hG]
  exact integral_mono hG.integral_prod_left hi fun ω => (hs ω).2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma centered_bound {f : Ω → ℝ} {g : Ω → E} {C a D : ℝ} {v : E}
    (hm : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hg : Integrable g μ) (hz : (∫ ω, g ω ∂μ) = 0)
    (hi : Integrable (fun ω => ‖g ω‖^2) μ) (ha : 0 ≤ a)
    (hs : (∫ ω, ‖g ω‖^2 ∂μ) ≤ D)
    (hb : ∀ ω, f ω ≤ C + a * ‖g ω‖^2 + ⟪v, g ω⟫) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ C + a * D := by
  have hi' := (integrable_const C).add (hi.const_mul a)
  have hi'' := hg.const_inner (𝕜 := ℝ) v
  have hf := (hi'.add hi'').mono_nonneg hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hb)
  refine ⟨hf, (integral_mono hf (hi'.add hi'') hb).trans ?_⟩
  erw [integral_add hi' hi'', integral_add (integrable_const C) (hi.const_mul a),
    integral_const_mul, integral_inner hg, hz]
  simpa using mul_le_mul_of_nonneg_left hs ha

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma sum_noise (h : IID (fun i (ξ : ℕ → Ω) => ξ i) μ P)
    {g : Ω → E} (hm : Measurable g) (hg : Integrable g μ) (hz : (∫ ω, g ω ∂μ) = 0)
    (hi : Integrable (fun ω => ‖g ω‖^2) μ) {D : ℝ} (hs : (∫ ω, ‖g ω‖^2 ∂μ) ≤ D)
    (n : ℕ) (v : E) :
    Integrable (fun ξ => ‖v + ∑ i ∈ Finset.range n, g (ξ i)‖^2) P ∧
      (∫ ξ, ‖v + ∑ i ∈ Finset.range n, g (ξ i)‖^2 ∂P) ≤ ‖v‖^2 + n * D := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have hp := centered_bound (f := fun ω => ‖v + g ω‖^2)
      (C := ‖v‖^2) (a := 1) (v := (2 : ℝ) • v)
      (by fun_prop) (fun _ => sq_nonneg _) hg hz hi zero_le_one hs
      (fun ω => by rw [norm_add_sq_real, real_inner_smul_left]; linarith)
    have hh := stream_bound h
      (F := fun ξ => ‖v + ∑ i ∈ Finset.range (n+1), g (ξ i)‖^2)
      (by fun_prop) (fun _ => sq_nonneg _) (hp.1.add (integrable_const ((n : ℝ) * D)))
      (fun ω => by
        simp only [Finset.sum_range_succ', Pi.add_apply]
        simpa only [add_assoc, add_comm (g ω)] using! ih (v + g ω))
    refine ⟨hh.1, hh.2.trans ?_⟩
    erw [integral_add hp.1 (integrable_const _), integral_const, probReal_univ, one_smul]
    push_cast
    linarith [hp.2]

lemma batch_noise (h : IID (fun i (ξ : ℕ → Ω) => ξ i) μ P)
    {g : Ω → E} (hm : Measurable g) (hg : Integrable g μ) (hz : (∫ ω, g ω ∂μ) = 0)
    (hi : Integrable (fun ω => ‖g ω‖^2) μ) {D : ℝ} (hs : (∫ ω, ‖g ω‖^2 ∂μ) ≤ D)
    {n : ℕ} (hn : 0 < n) :
    let b := fun ξ : ℕ → Ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (ξ i)
    Integrable b P ∧ (∫ ξ, b ξ ∂P) = 0 ∧ Integrable (fun ξ => ‖b ξ‖^2) P ∧
      (∫ ξ, ‖b ξ‖^2 ∂P) ≤ D / n := by
  have hp (i : ℕ) : MeasurePreserving (fun ξ : ℕ → Ω => ξ i) P μ :=
    ⟨h.measurable i, h.marginal i⟩
  have hi' (i : ℕ) (_ : i ∈ Finset.range n) : Integrable (fun ξ => g (ξ i)) P :=
    (hp i).integrable_comp_of_integrable hg
  dsimp only
  refine ⟨(integrable_finsetSum _ hi').smul _, ?_, ?_⟩
  · rw [integral_smul, integral_finsetSum _ hi']
    have he (i : ℕ) : (∫ ξ, g (ξ i) ∂P) = 0 := by
      rw [← integral_map (hp i).measurable.aemeasurable hm.aestronglyMeasurable, (hp i).map_eq, hz]
    simp [he]
  · have hp' := sum_noise h hm hg hz hi hs n 0
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hp'
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    refine ⟨hp'.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hp'.2 (sq_nonneg _)).trans
    exact le_of_eq (by field_simp)

end LongTails.Proofs.LocalAcceleration
