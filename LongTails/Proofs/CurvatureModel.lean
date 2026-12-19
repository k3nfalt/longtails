import LongTails.Proofs.CurvatureFamily
import LongTails.Proofs.AdaptiveIID
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.CurvatureModel

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

set_option backward.isDefEq.respectTransparency false

open LongTails.Setups.StochasticFullHessianSosp
open CurvatureBits CurvatureFamily ThirdOrderAffineCalculus EscapeChainSmooth

variable {d K B M : ℕ}

noncomputable def scale (r a : ℝ) (f : Space d → ℝ) (x : Space d) : ℝ := a * f (r • x)

lemma scaled {f : Space d → ℝ} (r a : ℝ) (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (scale r a f) :=
  contDiff_const.mul (hf.comp (contDiff_const_smul r))

noncomputable local instance (d : ℕ) : MeasurableSpace (Space d →L[ℝ] Space d) := borel _
local instance (d : ℕ) : BorelSpace (Space d →L[ℝ] Space d) := ⟨rfl⟩

lemma jet_measurable {f : Space d → ℝ} (hf : ContDiff ℝ 3 f) : Measurable (jet f) := by
  have hg := GradientDependentLocal.gradient_contDiff_two hf
  exact hf.continuous.measurable.prodMk (hg.continuous.measurable.prodMk
    (hg.continuous_fderiv (by norm_num)).measurable)

lemma jet_sum {I : Type} [Fintype I] (f : I → Space d → ℝ) (hf : ∀ i, ContDiff ℝ 3 (f i))
    (x : Space d) : ∑ i, jet (f i) x = jet (fun y => ∑ i, f i y) x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [jet, Prod.fst_sum, Prod.snd_sum, sum_gradient Finset.univ (fun i _ => hf i),
    sum_hessian Finset.univ (fun i _ => hf i)]

variable [NeZero B]

noncomputable def law (B M : ℕ) [NeZero B] : Measure (Coin B M) :=
  (PMF.uniformOfFintype (Coin B M)).toMeasure

instance probLaw : IsProbabilityMeasure (law B M) := by unfold law; infer_instance

lemma average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Coin B M → E) :
    ∫ ω, g ω ∂law B M = (Fintype.card (Coin B M) : ℝ)⁻¹ • ∑ ω, g ω := by
  simp [law, PMF.integral_eq_sum, PMF.uniformOfFintype_apply, Finset.smul_sum]

lemma boost_mean : ∫ ω, boost ω ∂law B M = 1 := by
  have h0 (k : Fin B) : k.val = 0 ↔ k = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  rw [average, Fintype.sum_prod_type, smul_eq_mul]
  simp only [boost, h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Coin, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul]
  have hB : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hs : (0 : ℝ) < Fintype.card (Fin M → Bool) := by positivity
  field_simp

lemma variance {E : Type*} [NormedAddCommGroup E] {f : Coin B M → E} {s : ℝ}
    (h : ∀ ω, ‖f ω‖ ≤ s * (boost ω + 1)) :
    ∫ ω, ‖f ω‖ ^ 2 ∂law B M ≤ 4 * B * s ^ 2 := by
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne B)
  calc
    _ ≤ ∫ ω, s ^ 2 * (((B : ℝ) + 2) * boost ω + 1) ∂law B M := by
      refine integral_mono Integrable.of_finite Integrable.of_finite fun ω => ?_
      have he : boost ω ^ 2 = (B : ℝ) * boost ω := by unfold boost; split <;> ring
      refine (pow_le_pow_left₀ (norm_nonneg _) (h ω) 2).trans ?_
      rw [mul_pow]
      exact le_of_eq (congrArg (s ^ 2 * ·) (by linarith))
    _ ≤ _ := by
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, boost_mean, integral_const, probReal_univ, one_smul]
      nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg s)]

variable [NeZero M] (h : 2 * K * M ≤ d) (θ : Labels K M) (r a : ℝ)

noncomputable def loss (ω : Coin B M) := scale r a (sample h θ ω)

omit [NeZero B] in
lemma loss_smooth (ω : Coin B M) : ContDiff ℝ 3 (loss h θ r a ω) :=
  scaled _ _ (sample_smooth h θ ω)

lemma jet_mean (x : Space d) :
    ∫ ω, jet (loss h θ r a ω) x ∂law B M = jet (scale r a (base h θ)) x := by
  let F := scale r a (base h θ)
  let G := fun ω : Coin B M => scale r a (noise h θ ω)
  have hg (ω : Coin B M) : ContDiff ℝ 3 (G ω) := scaled _ _ (noise_smooth h θ ω)
  have hf : ContDiff ℝ 3 F := scaled _ _ (base_smooth h θ)
  have e (ω : Coin B M) : jet (loss h θ r a ω) x = jet F x + jet (G ω) x := by
    have he : loss h θ r a ω = fun y => F y + G ω y := by
      funext y
      exact mul_add _ _ _
    rw [he, jet, add_gradient hf (hg ω), add_hessian hf (hg ω)]
    rfl
  have hz : (fun y => ∑ ω, G ω y) = fun _ => (0 : ℝ) := by
    funext y
    simp only [G, scale, ← Finset.mul_sum, noise_sum, mul_zero]
  rw [average]
  simp only [e, Finset.sum_add_distrib, jet_sum G hg, hz, Finset.sum_const, Finset.card_univ]
  have hj : jet (fun _ : Space d => (0 : ℝ)) x = 0 := by simp [jet, gradient_fun_const']
  rw [hj, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  positivity

lemma model {σ σh : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hg : 4 * (B : ℝ) * (a * r * 2 ^ 55) ^ 2 ≤ σ ^ 2)
    (hh : 4 * (B : ℝ) * (a * r ^ 2 * 2 ^ 55) ^ 2 ≤ σh ^ 2) :
    Model (scale r a (base h θ)) (loss h θ r a) (law B M) σ σh := by
  refine ⟨fun ω => (loss_smooth h θ r a ω).of_le (by norm_num),
    measurable_from_prod_countable_left (fun ω => jet_measurable (loss_smooth h θ r a ω)),
    fun _ => Integrable.of_finite, jet_mean h θ r a, fun _ => Integrable.of_finite, ?_,
    fun _ => Integrable.of_finite, ?_⟩
  · intro x
    refine le_trans (variance fun ω => ?_) hg
    unfold loss scale
    rw [scale_gradient (sample_smooth h θ ω), scale_gradient (base_smooth h θ)]
    rw [show sample h θ ω = fun y => base h θ y + noise h θ ω y from rfl,
      add_gradient (base_smooth h θ) (noise_smooth h θ ω),
      smul_add, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc _ (2 ^ 55 : ℝ)]
    exact mul_le_mul_of_nonneg_left (noise_bound h θ ω _).2.1 (by positivity)
  · intro x
    refine le_trans (variance fun ω => ?_) hh
    unfold loss scale
    rw [scale_hessian (sample_smooth h θ ω), scale_hessian (base_smooth h θ)]
    rw [show sample h θ ω = fun y => base h θ y + noise h θ ω y from rfl,
      add_hessian (base_smooth h θ) (noise_smooth h θ ω),
      smul_add, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc _ (2 ^ 55 : ℝ)]
    exact mul_le_mul_of_nonneg_left (noise_bound h θ ω _).2.2 (by positivity)

end LongTails.Proofs.CurvatureModel
