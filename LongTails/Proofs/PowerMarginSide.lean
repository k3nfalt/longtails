import LongTails.Proofs.PowerMarginAxle
import LongTails.Proofs.PowerMarginHeat

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSide

open PowerMarginStein PowerMarginAxle PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} {Z : Auxiliary S}

def Constant {α : Type*} (Z : Auxiliary S) (f : E → α) :=
  ∀ x v, f (x+Z.I v) = f x

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gap (Z : Auxiliary S) (i : Fin n) (t : Tape n) : Constant Z (F.gap i t) := by
  intro x v
  rw [Forest.gap,Forest.gap,inner_add_right,Z.pure,add_zero]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma likely (Z : Auxiliary S) (k : ℕ) (t : Tape n) : Constant Z (F.likelihood k t) := by
  intro x v
  unfold Forest.likelihood Trial.mass
  apply prod_congr rfl
  intro i _
  split
  · exact congrArg (PowerMarginResponse.bit F.m (polarity (t i))) (gap Z i t x v)
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma still (Z : Auxiliary S) (k : ℕ) (t : Tape n) :
    Constant Z (Auxiliary.residual S k t) := by
  intro x v
  have he : latent S (x+Z.I v) = latent S x := by
    apply ext_inner_left ℝ
    intro u
    rw [PowerMarginDual.coord,PowerMarginDual.coord,inner_add_right,
      real_inner_comm (Z.I v) (S.J u),Z.perp,add_zero]
  rw [Auxiliary.residual,Auxiliary.residual,he,Shelf.row,Shelf.row]
  congr 1
  exact sum_congr rfl fun i _ => by
    unfold Forest.mark
    rw [gap Z i t x v]

omit [MeasurableSpace E] [BorelSpace E] in
lemma silent (Z : Auxiliary S) (D : Fin n → Tape n → V →ₗ[ℝ] V) (u : ℕ → ℝ) (t : Tape n) :
    Constant Z (mix u (err S D) t) := by
  intro x v
  simp only [mix,Finset.sum_apply,Pi.smul_apply,err,back,mat,still Z _ t x v]

lemma average {v : V} (hv : ‖v‖ = 1) {a : E → ℝ} (ha : Constant Z a)
    {g : E → ℝ → ℝ} (hg : ∀ x u, g (x+Z.I u) = g x)
    (hi : Integrable (fun x => a x * g x ⟪v,Z.noise x⟫) (stdGaussian E)) :
    (∫ x, a x * g x ⟪v,Z.noise x⟫ ∂stdGaussian E) =
    ∫ x, a x * (∫ z, g x z ∂gaussianReal 0 1) ∂stdGaussian E := by
  have hu := (Z.I.norm_map v).trans hv
  have hm := slide_map hu
  have hh := hi.aestronglyMeasurable
  rw [← hm.map_eq] at hh
  conv_lhs => rw [← hm.map_eq]
  have ht := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  simp only [Function.comp_def] at ht
  rw [integral_map hm.measurable.aemeasurable hh,
    integral_prod _ ht]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  have he : ⟪v,Z.noise (slide (Z.I v) (x,z))⟫ = z := by
    rw [Z.coord,slide,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    simp
  simp only [he]
  rw [slide,← Z.I.map_smul,ha x _,hg x _]

lemma unit_square :
    (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

lemma project {v : V} (hv : ‖v‖ ≤ 1) {a : E → ℝ} (ha : Constant Z a)
    (hi : Integrable a (stdGaussian E)) (hn : ∀ x, 0 ≤ a x) :
    Integrable (fun x => a x * ⟪v,Z.noise x⟫^2) (stdGaussian E) ∧
    (∫ x, a x * ⟪v,Z.noise x⟫^2 ∂stdGaussian E) ≤ ∫ x, a x ∂stdGaussian E := by
  by_cases h : v = 0
  · simpa [h] using integral_nonneg (μ:=stdGaussian E) hn
  have hp := norm_pos_iff.mpr h
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,h]
  have he x : ⟪v,Z.noise x⟫ = ‖v‖ * ⟪u,Z.noise x⟫ := by
    unfold u
    rw [real_inner_smul_left,mul_inv_cancel_left₀ hp.ne']
  have hm := slide_map ((Z.I.norm_map u).trans hu)
  let q := fun x => a x * ⟪u,Z.noise x⟫^2
  have hq : Integrable q (stdGaussian E) := by
    have hc : AEStronglyMeasurable q (stdGaussian E) := hi.aestronglyMeasurable.mul
      (show Continuous (fun x => ⟪u,Z.noise x⟫^2) by fun_prop).aestronglyMeasurable
    apply (hm.integrable_comp hc).mp
    have he' (p : E × ℝ) : q (slide (Z.I u) p) = a p.1 * p.2^2 := by
      have hh := (Z.I.norm_map u).trans hu
      unfold q
      rw [Z.coord,slide,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh,
        ← Z.I.map_smul,ha p.1 _]
      simp
    have hz : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs] using
        ((memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by simp)).integrable_norm_pow' (p:=2))
    simpa only [Function.comp_def,he'] using
      (show Integrable (fun p : E × ℝ => a p.1 * p.2^2)
        ((stdGaussian E).prod (gaussianReal 0 1)) from hi.smul_prod hz)
  have hv' x : a x * ⟪v,Z.noise x⟫^2 = ‖v‖^2 * q x := by unfold q; rw [he]; ring
  simp_rw [hv']
  refine ⟨hq.const_mul _,?_⟩
  have hx : (∫ x, q x ∂stdGaussian E) = ∫ x, a x ∂stdGaussian E := by
    simpa only [unit_square,mul_one] using average hu ha (g:=fun _ z => z^2) (by intros; rfl) hq
  rw [integral_const_mul,hx]
  exact mul_le_of_le_one_left (integral_nonneg hn) (pow_le_one₀ (norm_nonneg _) hv)

end LongTails.Proofs.PowerMarginSide
