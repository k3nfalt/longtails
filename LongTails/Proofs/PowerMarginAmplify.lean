import LongTails.Proofs.PowerMarginReserve

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginAmplify

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginReserve

variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {n : ℕ} (F : Forest n E)

noncomputable def act (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (D : Tape n → V →ₗ[ℝ] W) : Bundle n E V →ₗ[ℝ] Bundle n E W where
  toFun f := WithLp.toLp 2 fun t => ((D t).toContinuousLinearMap.compLpₗ 2 (stdGaussian E)) (f t)
  map_add' x y := by ext1 t; simp [map_add]
  map_smul' a x := by ext1 t; simp [map_smul]

noncomputable def liftOp (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :
    (Tape n → V →ₗ[ℝ] W) →ₗ[ℝ] Bundle n E V →ₗ[ℝ] Bundle n E W where
  toFun := act E
  map_add' D G := by
    apply LinearMap.ext
    intro f
    apply PiLp.ext
    intro t
    rw [LinearMap.add_apply,PiLp.add_apply]
    exact ContinuousLinearMap.add_compLp (D t).toContinuousLinearMap
      (G t).toContinuousLinearMap (f t)
  map_smul' a D := by
    apply LinearMap.ext
    intro f
    apply PiLp.ext
    intro t
    rw [RingHom.id_apply,LinearMap.smul_apply,PiLp.smul_apply]
    exact ContinuousLinearMap.smul_compLp a (D t).toContinuousLinearMap (f t)

noncomputable def applyOp (D : Tape n → V →ₗ[ℝ] W) (f : Tape n → E → V) (t : Tape n) (x : E) :=
  D t (f t x)

omit [FiniteDimensional ℝ W] [BorelSpace E] in
lemma nice (D : Tape n → V →ₗ[ℝ] W) {f : Tape n → E → V} (hf : Nice f) :
    Nice (applyOp D f) := fun t => (D t).toContinuousLinearMap.comp_memLp' (hf t)

omit [FiniteDimensional ℝ W] in
lemma action (D : Tape n → V →ₗ[ℝ] W) {f : Tape n → E → V} (hf : Nice f) :
    liftOp E D (pack F f) = pack F (applyOp D f) := by
  apply PiLp.ext
  intro t
  apply Lp.ext
  let L := (D t).toContinuousLinearMap
  change L.compLp (pack F f t) =ᵐ[stdGaussian E] _
  filter_upwards [L.coeFn_compLp (pack F f t),eval F hf t,eval F (nice D hf) t] with x h hx hy
  rw [h,hx,hy,map_smul]
  rfl

omit [BorelSpace E] [FiniteDimensional ℝ W] in
lemma contraction {D : Tape n → V →ₗ[ℝ] W} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ t x, ‖D t x‖ ≤ B*‖x‖) (f : Bundle n E V) : ‖liftOp E D f‖ ≤ B*‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ f,mul_sum]
  apply sum_le_sum
  intro t _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let L := (D t).toContinuousLinearMap
  have hL : ‖L‖ ≤ B := L.opNorm_le_bound hB (hd _)
  exact (L.norm_compLp_le (f t)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

omit [BorelSpace E] [FiniteDimensional ℝ W] in
lemma amplify {D : Fin n → Tape n → V →ₗ[ℝ] W} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ t, Family (fun i => D i t) B) : Family (fun i => liftOp E (D i)) B := by
  intro f u hu
  have h (t : Tape n) (x : V) : ‖(∑ i : Fin n, u i • D i) t x‖ ≤ B*‖x‖ := by
    simpa only [combine,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,
      LinearMap.smul_apply] using hd t x u hu
  simpa only [combine,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using
    contraction hB h f

end LongTails.Proofs.PowerMarginAmplify
