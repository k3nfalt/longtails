import LongTails.Proofs.SampleAsyncWall
import LongTails.Proofs.SampleAsyncPack
import LongTails.Proofs.AbcHardContinuity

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

variable {M d D n : ℕ}

abbrev MapSet (M n d : ℕ) := Fin M → (Fin (n+1) ↪ Fin (d+1))

def part (b : Blocks M d D) (S : Scale) (x₀ x : Space D) (i : Fin M) :=
  sel (column b i) (toUnit S x₀ x)

def target (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :=
  S.a * ∑ i, lane (π i) (part b S x₀ x i)

def full (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :=
  (S.a / S.lam) • pack b (fun i => slope (π i) (part b S x₀ x i))

lemma full_deriv (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :
    HasGradientAt (target b S π x₀) (full b S π x₀ x) x := by
  let v := fun i => slope (π i) (part b S x₀ x i)
  have he (i : Fin M) :
      HasGradientAt (fun y => lane (π i) (sel (column b i) y))
        ((sel (column b i)).adjoint (v i)) (toUnit S x₀ x) := by
    have hh := (lane_gradient (π i) (part b S x₀ x i)).hasFDerivAt.comp (toUnit S x₀ x)
      (sel (column b i)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hh using 1
    · rfl
    · ext w
      exact (sel (column b i)).adjoint_inner_left _ _
  have hsum : HasGradientAt (fun y => ∑ i, lane (π i) (sel (column b i) y))
      (pack b v) (toUnit S x₀ x) := by
    rw [hasGradientAt_iff_hasFDerivAt,pack,map_sum]
    exact HasFDerivAt.fun_sum fun i _ => (he i).hasFDerivAt
  have hd := (hsum.hasFDerivAt.comp x (toUnit_hasFDerivAt S x₀ x)).const_mul S.a
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd using 1
  · rfl
  · ext w
    simp only [full,v,InnerProductSpace.toDual_apply_apply,real_inner_smul_left,
      smul_apply,smul_eq_mul,ContinuousLinearMap.coe_comp,Function.comp_apply,
      ContinuousLinearMap.coe_id',id_eq,ContinuousLinearMap.map_smul]
    ring

lemma grad_eq (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :
    gradient (target b S π x₀) x = full b S π x₀ x := (full_deriv b S π x₀ x).gradient

lemma full_gap (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :
    target b S π x₀ x₀ - target b S π x₀ x ≤ S.a * (M * (3*((n:ℝ)+1))) := by
  rw [target,target,← mul_sub,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ S.ha.le
  have hz (i : Fin M) : part b S x₀ x₀ i = 0 := by simp [part,toUnit]
  simp_rw [hz]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => lane_gap (π i) (part b S x₀ x i))

lemma full_lip (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x y : Space D) :
    ‖full b S π x₀ x - full b S π x₀ y‖ ≤ 1025*S.a/S.lam^2 * ‖x-y‖ := by
  let u := fun i => slope (π i) (part b S x₀ x i) - slope (π i) (part b S x₀ y i)
  have hl (i : Fin M) : ‖u i‖^2 ≤
      (1025:ℝ)^2 * ‖sel (column b i) (toUnit S x₀ x - toUnit S x₀ y)‖^2 := by
    rw [map_sub,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (slope_lip _ _ _) _
  have h : ‖pack b u‖ ≤ 1025 * ‖toUnit S x₀ x - toUnit S x₀ y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pack_sq,mul_pow]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pieces_sq b _) (by positivity)
  have hp := div_pos S.ha S.hlam
  rw [full,full,← smul_sub,pack_sub,norm_smul,Real.norm_of_nonneg hp.le]
  rw [toUnit_norm_sub] at h
  exact (mul_le_mul_of_nonneg_left h hp.le).trans (by apply le_of_eq; ring)

lemma full_sq (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :
    ‖full b S π x₀ x‖^2 = (S.a/S.lam)^2 *
      ∑ i, ‖slope (π i) (part b S x₀ x i)‖^2 := by
  rw [full,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,pack_sq]

lemma full_bound (b : Blocks M d D) (S : Scale) (π : MapSet M n d) (x₀ x : Space D) :
    ‖full b S π x₀ x‖^2 ≤ (S.a/S.lam)^2 * (M * (27^2*((n:ℝ)+1))) := by
  rw [full_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he (i : Fin M) := pow_le_pow_left₀ (norm_nonneg _)
    (slope_bound (π i) (part b S x₀ x i)) 2
  simpa only [mul_pow,Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

def secret (π : Fin (n+1) ↪ Fin D) (x : Space D) :=
  hardGrad π x - knownGrad π (stage (sel π x)) x

lemma secret_size (π : Fin (n+1) ↪ Fin D) (x : Space D) :
    ‖secret π x‖ ≤ 29 := secret_bound π _ x (small_of_stage _)

set_option maxHeartbeats 600000 in
lemma secret_meas (π : Fin (n+1) ↪ Fin D) : Measurable (secret π) := by
  let u : Scale := ⟨1,1,by norm_num,by norm_num⟩
  have he : Measurable fun x => stage (sel π x) := by
    simpa [toUnit,u] using stage_measurable u π 0
  let F : Space D × ℕ → Space D := fun z => knownGrad π z.2 z.1
  have hm : Measurable F := by
    apply measurable_from_prod_countable_left
    intro k
    exact (knownGrad_continuous π k).measurable
  have eh : secret π = fun x => hardGrad π x - (F ∘ fun y => (y,stage (sel π y))) x := rfl
  rw [eh]
  exact (hardGrad_continuous π).measurable.sub (hm.comp (measurable_id.prodMk he))

end LongTails.Proofs.SampleAsync
