import LongTails.Proofs.SampleAsyncTarget
import LongTails.Proofs.SampleAsyncMass

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace


open LongTails.Proofs.AbcHardContinuity

variable {M d D n H : ℕ}

def emission (π : Fin (n+1) ↪ Fin D) (x : Space D) (i : Fin M) (u : Fin H) :=
  slope π x + noise i u • secret π x

def report (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) (u : Fin H) :=
  (S.a / S.lam) • pack b (fun i => emission (π i) (part b S x₀ x i) i u)

lemma report_diff (b : Blocks M d D) (S : Scale) (π : MapSet M n d)
    (x₀ x : Space D) (u : Fin H) :
    report b S π x₀ x u - full b S π x₀ x =
      (S.a / S.lam) • pack b (fun i => noise i u • secret (π i) (part b S x₀ x i)) := by
  rw [report,full,← smul_sub,pack_sub]
  simp only [emission,add_sub_cancel_left]

lemma error_sq (b : Blocks M d D) (S : Scale) (π : MapSet M n d)
    (x₀ x : Space D) (u : Fin H) :
    ‖report b S π x₀ x u - full b S π x₀ x‖^2 ≤
      (S.a/S.lam)^2 * (∑ i : Fin M, noise i u ^ 2) * 29^2 := by
  rw [report_diff,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,pack_sq,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (secret_size _ _) _) (sq_nonneg _)

set_option maxHeartbeats 600000 in
lemma report_meas (b : Blocks M d D) (S : Scale) (π : MapSet M n d)
    (x₀ : Space D) :
    Measurable (Function.uncurry (report (H := H) b S π x₀)) := by
  apply measurable_from_prod_countable_left
  intro u
  have hp (i : Fin M) : Measurable fun x => part b S x₀ x i :=
    ((sel (column b i)).continuous.comp (toUnit_continuous S x₀)).measurable
  have hs (i : Fin M) : Continuous (slope (π i)) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨1025,by norm_num⟩) (fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact slope_lip (π i) x y)).continuous
  have he (i : Fin M) : Measurable fun x => emission (π i) (part b S x₀ x i) i u :=
    ((hs i).measurable.comp (hp i)).add
      ((measurable_const (a := noise i u)).smul ((secret_meas (π i)).comp (hp i)))
  exact (measurable_const (a := S.a / S.lam)).smul (Finset.measurable_fun_sum _ fun i _ =>
    (sel (column b i)).adjoint.continuous.measurable.comp (he i))

variable [NeZero H]

lemma report_mean (b : Blocks M d D) (S : Scale) (π : MapSet M n d)
    (x₀ x : Space D) (hm : M ≤ H) :
    ∫ u, report b S π x₀ x u ∂uniform H = full b S π x₀ x := by
  have hz : ∫ u, (report b S π x₀ x u - full b S π x₀ x) ∂uniform H = 0 := by
    simp_rw [report_diff,pack,map_smul]
    rw [integral_smul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp only [integral_smul_const,noise_mean hm,zero_smul,Finset.sum_const_zero,smul_zero]
  rw [integral_sub Integrable.of_finite (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_eq_zero] at hz
  exact hz

lemma report_variance (b : Blocks M d D) (S : Scale) (π : MapSet M n d)
    (x₀ x : Space D) (hm : M ≤ H) :
    ∫ u, ‖report b S π x₀ x u - full b S π x₀ x‖^2 ∂uniform H ≤
      (S.a/S.lam)^2 * (M*((H:ℝ)-1)) * 29^2 := by
  apply (integral_mono (μ := uniform H) Integrable.of_finite Integrable.of_finite
    (error_sq b S π x₀ x)).trans
  rw [integral_mul_const,integral_const_mul,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [noise_variance hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    le_refl]

structure Fits (p : Params) (M n H : ℕ) (S : Scale) : Prop where
  size : M ≤ H
  smooth : 1025*S.a/S.lam^2 ≤ p.L
  gap : S.a * (M * (3*((n:ℝ)+1))) ≤ p.Δ
  mean : (S.a/S.lam)^2 * (M * (27^2*((n:ℝ)+1))) ≤ (p.G/2)^2
  noiseMax : (S.a/S.lam)^2 * ((H:ℝ)^2 + M) * 29^2 ≤ (p.G/2)^2
  variance : (S.a/S.lam)^2 * (M*((H:ℝ)-1)) * 29^2 ≤ p.σ^2

variable {p : Params}

def tape (H : ℕ) [NeZero H] : ProbabilityMeasure (ℕ → Fin H) := ⟨draws H,inferInstance⟩

def hard (H : ℕ) [NeZero H] (b : Blocks M d p.d) (S : Scale) (π : MapSet M n d) :=
  workers (tape H) (report b S π p.x0) (order p H M)

lemma allowed (b : Blocks M d p.d) (S : Scale) (π : MapSet M n d)
    (hv : spec.valid p) (h : Fits p M n H S) :
    spec.admissible p (target b S π p.x0) (hard (p := p) H b S π) := by
  have hg := hv.2.2.2.1
  have hsg : LongTails.Setups.StochasticSmoothAndConvex.IsStochasticGradient
      (Point p) (Fin H) (uniform H) (target b S π p.x0) (report b S π p.x0) p.σ := by
    refine ⟨report_meas _ _ _ _,fun _ => Integrable.of_finite,?_,fun _ => Integrable.of_finite,?_⟩
    · intro x
      rw [grad_eq]
      exact report_mean _ _ _ _ _ h.size
    · intro x
      rw [grad_eq]
      exact (report_variance _ _ _ _ _ h.size).trans h.variance
  refine ⟨fun x => (full_deriv b S π p.x0 x).hasFDerivAt.differentiableAt,?_,
    ⟨target b S π p.x0 p.x0 - p.Δ,?_,by linarith⟩, Fin H,inferInstance,
    ⟨uniform H,inferInstance⟩,tape H,report b S π p.x0,order p H M,draws_iid H, hsg,
    ?_,order_measurable p H M,rfl⟩
  · intro x y
    rw [grad_eq,grad_eq]
    exact (full_lip _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right h.smooth (norm_nonneg _))
  · intro x
    linarith [(full_gap b S π p.x0 x).trans h.gap]
  · intro x u
    have hu := error_sq b S π p.x0 x u
    have he := hu.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (noise_sq u) (sq_nonneg _)) (sq_nonneg _)).trans h.noiseMax)
    have h₁ := le_of_sq_le_sq he (by positivity)
    have h₂ := le_of_sq_le_sq ((full_bound b S π p.x0 x).trans h.mean) (by positivity)
    exact (norm_le_norm_sub_add _ (full b S π p.x0 x)).trans (by linarith)

end LongTails.Proofs.SampleAsync
