import LongTails.Proofs.PowerMarginOverhang
import LongTails.Proofs.PowerMarginFlow

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSpin

open PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} (S : Shelf F V)

structure Auxiliary {F : Forest n E} (S : Shelf F V) where
  I : V →ₗᵢ[ℝ] E
  perp : ∀ u v, ⟪I u,S.J v⟫ = 0
  pure : ∀ i t u, ⟪F.v i t,I u⟫ = 0

namespace Auxiliary

variable {S} (Z : Auxiliary S)

noncomputable def noise := (LinearMap.adjoint Z.I.toLinearMap).toContinuousLinearMap

noncomputable def shift (s : ℝ) (v : V) := Z.I v - s • S.J v

omit [MeasurableSpace E] [BorelSpace E] in
lemma coord (v : V) (x : E) : ⟪v,Z.noise x⟫ = ⟪Z.I v,x⟫ :=
  LinearMap.adjoint_inner_right _ _ _

lemma finite : MemLp Z.noise 2 (stdGaussian E) :=
  Z.noise.comp_memLp' IsGaussian.memLp_two_id

omit [MeasurableSpace E] [BorelSpace E] in
lemma move (s : ℝ) (v : V) : Z.noise (Z.shift s v) = v := by
  apply ext_inner_left ℝ
  intro w
  rw [coord,shift,inner_sub_right,real_inner_smul_right,Z.perp,Z.I.inner_map_map,mul_zero,sub_zero]

noncomputable def residual (S : Shelf F V) (k : ℕ) (t : Tape n) (x : E) :=
  latent S x - S.row k t x

lemma regular (S : Shelf F V) (k : ℕ) : Nice (residual S k) :=
  fun t => (prior S).sub (S.nice k t)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pure_score (k : ℕ) (t : Tape n) (x : E) (v : V) : ⟪F.signal k t x,Z.I v⟫ = 0 := by
  rw [Forest.signal,sum_inner]
  apply sum_eq_zero
  intro i _
  split
  · rw [real_inner_smul_left,Z.pure,mul_zero]
  exact inner_zero_left _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma motion (s : ℝ) (v : V) {k : ℕ} (hk : k ≤ n) (t : Tape n) :
    Flow (Z.shift s v) (F.likelihood k t)
      (fun x => F.likelihood k t x * (-(s*⟪v,S.row k t x⟫))) := by
  intro x
  refine ⟨_,F.derivative k hk t x,?_⟩
  change F.likelihood k t x * ⟪F.signal k t x,Z.shift s v⟫ = _
  dsimp only
  rw [shift,inner_sub_right,real_inner_smul_right,Z.pure_score,zero_sub,
    real_inner_comm (S.row k t x) v,S.compress]

lemma tilted (s : ℝ) (v : V) {k : ℕ} (hk : k ≤ n) (t : Tape n) {a b : E → ℝ}
    (ha : Flow (Z.shift s v) a b) (hi : MemLp a 2 (stdGaussian E))
    (hb : Integrable b (stdGaussian E)) :
    (∫ x, F.likelihood k t x * (⟪v,Z.noise x⟫ * a x) ∂stdGaussian E) =
    (∫ x, F.likelihood k t x * b x ∂stdGaussian E) +
    s * ∫ x, F.likelihood k t x * (⟪v,residual S k t x⟫ * a x) ∂stdGaussian E := by
  let L := F.likelihood k t
  have hq := weighted F (((S.nice k t).const_inner v).integrable_mul hi) k hk t
  have hz := weighted F ((Z.finite.const_inner v).integrable_mul hi) k hk t
  have hx := weighted F (((prior S).const_inner v).integrable_mul hi) k hk t
  have hd := weighted F hb k hk t
  simp only [Pi.mul_apply] at hq hz hx
  have h₁ := (Z.motion s v hk t).mul ha
  have he (x : E) : L x*b x + L x * -(s*⟪v,S.row k t x⟫)*a x =
      L x*b x - s * (L x * (⟪v,S.row k t x⟫*a x)) := by ring
  have ht (x : E) : ⟪Z.shift s v,x⟫ * (L x*a x) =
      L x*(⟪v,Z.noise x⟫*a x) - s*(L x*(⟪v,latent S x⟫*a x)) := by
    rw [shift,inner_sub_left,real_inner_smul_left,coord,PowerMarginDual.coord]; ring
  unfold L at he ht
  have hs := h₁.stein (weighted F (hi.integrable (by norm_num)) k hk t)
    (by simp_rw [he]; exact hd.sub (hq.const_mul s))
    (by simp_rw [ht]; exact hz.sub (hx.const_mul s))
  simp_rw [he,ht] at hs
  rw [integral_sub hz (hx.const_mul s),integral_sub hd (hq.const_mul s),
    integral_const_mul,integral_const_mul] at hs
  simp_rw [residual,inner_sub_right,sub_mul,mul_sub]
  rw [integral_sub hx hq]
  linarith only [hs]

end Auxiliary

def Stable (A : E → V →L[ℝ] V) :=
  Continuous A ∧ ∃ c, ∀ x, ‖A x‖ ≤ c

variable {A B : E → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
lemma Stable.map (h : Stable A) {q : E → V} (hq : MemLp q 2 (stdGaussian E)) :
    MemLp (fun x => A x (q x)) 2 (stdGaussian E) := by
  obtain ⟨hc,c,hc'⟩ := h
  refine (hq.norm.const_smul c).mono
    ((show Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk hq.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _)]
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hc' x).trans
    (le_abs_self _)) (norm_nonneg _))

omit [FiniteDimensional ℝ V] in
lemma Stable.against (h : Stable B) (v : V) {q : E → V} (hq : MemLp q 2 (stdGaussian E)) :
    MemLp (fun x => ⟪q x,B x v⟫) 2 (stdGaussian E) := by
  obtain ⟨hc,c,hc'⟩ := h
  refine (hq.norm.const_smul (c*‖v‖)).mono
    (hq.aestronglyMeasurable.inner (hc.clm_apply continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact (norm_inner_le_norm (𝕜:=ℝ) (q x) (B x v)).trans (mul_le_mul_of_nonneg_left (((B x).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (hc' _) (norm_nonneg _)).trans (le_abs_self _))) (norm_nonneg _))

end LongTails.Proofs.PowerMarginSpin

namespace LongTails.Proofs.PowerMarginSpin

open PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {A B : E → V →L[ℝ] V}

abbrev Stack (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  PiLp 2 (fun _ : Fin (finrank ℝ V) => V)

noncomputable def columns (L : V →L[ℝ] V) : Stack V :=
  WithLp.toLp 2 fun i => L (basis V i)

lemma contract (D G : V →L[ℝ] V) (U : Submodule ℝ V)
    (h : ∀ x, G (U.starProjection x) = G x) :
    ∑ i, ⟪D (U.starProjection (basis V i)),G (basis V i)⟫ =
    ⟪columns D,columns G⟫ := by
  rw [PiLp.inner_apply]
  let X := basis V
  have he (i) : ⟪D (U.starProjection (X i)),G (X i)⟫ =
      ∑ j, ⟪X j,U.starProjection (X i)⟫*⟪D (X j),G (X i)⟫ := by
    have hx := congrArg (fun v => ⟪D v,G (X i)⟫) (X.sum_repr' (U.starProjection (X i)))
    simpa only [map_sum,map_smul,sum_inner,real_inner_smul_left] using hx.symm
  have hh (j) : ∑ i, ⟪X j,U.starProjection (X i)⟫*⟪D (X j),G (X i)⟫ =
      ⟪D (X j),G (X j)⟫ := by
    have hx := congrArg (fun v => ⟪D (X j),G v⟫) (X.sum_repr' (U.starProjection (X j)))
    simp_rw [← Submodule.inner_starProjection_left_eq_right,real_inner_comm _ (U.starProjection _)]
    simpa only [map_sum,map_smul,inner_sum,real_inner_smul_right,h] using hx
  change ∑ i, ⟪D (U.starProjection (X i)),G (X i)⟫ = ∑ i, ⟪D (X i),G (X i)⟫
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hh i

lemma Stable.cols (h : Stable A) : MemLp (fun x => columns (A x)) 2 (stdGaussian E) :=
  MemLp.of_eval_piLp fun _ => h.map (memLp_const _)

omit [FiniteDimensional ℝ V] in
lemma Stable.direct (h : Stable A) (k : Stable B) (z v : V) :
    Integrable (fun x => ⟪A x z,B x v⟫) (stdGaussian E) :=
  (k.against v (h.map (memLp_const z))).integrable (by norm_num)

lemma one_axis (s : ℝ) {k : ℕ} (hk : k ≤ n) (t : Tape n) (v w : V)
    (ha : Stable A) (hb : Stable B)
    (hf : Flow (Z.shift s v) A (fun _ => 0))
    (hg : Flow (Z.shift s v) B (fun _ => 0)) :
    (∫ x, F.likelihood k t x * (⟪v,Z.noise x⟫ * ⟪A x (Z.noise x),B x w⟫) ∂stdGaussian E) =
    (∫ x, F.likelihood k t x * ⟪A x v,B x w⟫ ∂stdGaussian E) +
    s * ∫ x, F.likelihood k t x *
      (⟪v,Auxiliary.residual S k t x⟫ * ⟪A x (Z.noise x),B x w⟫) ∂stdGaussian E := by
  refine Z.tilted s v hk t ?_ (hb.against w (ha.map Z.finite)) (ha.direct hb v w)
  refine ((hf.still (Flow.linear _ Z.noise)).dot (hg.still (Flow.const _ w))).eq ?_
  intro x
  simp [Z.move]


lemma together {k : ℕ} (hk : k ≤ n) (t : Tape n) {U : Submodule ℝ V}
    (ha : Stable A) (hb : Stable B) (hu : ∀ x y, B x (U.starProjection y) = B x y)
    {q : E → V} (hq : MemLp q 2 (stdGaussian E)) :
    (∫ x, F.likelihood k t x * ⟪A x (Z.noise x),B x (q x)⟫ ∂stdGaussian E) =
    ∑ i, ∫ x, F.likelihood k t x *
      (⟪U.starProjection (basis V i),q x⟫ * ⟪A x (Z.noise x),B x (basis V i)⟫) ∂stdGaussian E := by
  let X := basis V
  have hi (i : Fin (finrank ℝ V)) (_ : i ∈ univ) := weighted F
    ((hq.const_inner (U.starProjection (X i))).integrable_mul
      (hb.against (X i) (ha.map Z.finite))) k hk t
  simp only [Pi.mul_apply] at hi
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← mul_sum]
  simp_rw [Submodule.inner_starProjection_left_eq_right]
  have he := congrArg (fun v => F.likelihood k t x * ⟪A x (Z.noise x),B x v⟫)
    (X.sum_repr' (U.starProjection (q x)))
  simpa only [map_sum,map_smul,inner_sum,real_inner_smul_right,hu] using he.symm

lemma transfer (s : ℝ) {k : ℕ} (hk : k ≤ n) (t : Tape n) {U : Submodule ℝ V}
    (ha : Stable A) (hb : Stable B) (hu : ∀ x y, B x (U.starProjection y) = B x y)
    (hf : ∀ v ∈ U, Flow (Z.shift s v) A (fun _ => 0))
    (hg : ∀ v ∈ U, Flow (Z.shift s v) B (fun _ => 0)) :
    (∫ x, F.likelihood k t x * ⟪A x (Z.noise x),B x (Z.noise x)⟫ ∂stdGaussian E) =
    (∫ x, F.likelihood k t x * ⟪columns (A x),columns (B x)⟫ ∂stdGaussian E) +
    s * ∫ x, F.likelihood k t x *
      ⟪A x (Z.noise x),B x (Auxiliary.residual S k t x)⟫ ∂stdGaussian E := by
  rw [together Z hk t ha hb hu Z.finite,together Z hk t ha hb hu (Auxiliary.regular S k t)]
  have he (x : E) : ⟪columns (A x),columns (B x)⟫ =
      ∑ i, ⟪A x (U.starProjection (basis V i)),B x (basis V i)⟫ :=
    (contract _ _ U (hu x)).symm
  simp_rw [he,mul_sum]
  rw [integral_finsetSum _ (fun i _ => weighted F (ha.direct hb _ _) k hk t),← sum_add_distrib]
  exact sum_congr rfl fun i _ => one_axis Z s hk t _ _ ha hb
    (hf _ (U.starProjection_apply_mem _)) (hg _ (U.starProjection_apply_mem _))

end LongTails.Proofs.PowerMarginSpin
