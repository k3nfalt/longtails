import LongTails.Proofs.GatedEscapeGaussian
import LongTails.Proofs.PowerMarginPanelWaste

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginErosion SymmetricReverseFisherGaussian

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma tax_light : Light (tax (k:=k) (d:=d)) := by
  refine ⟨?_,fun B => (tax_range B).1,k*(d:ℝ),fun B => (tax_range B).2⟩
  unfold tax spread
  fun_prop

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma waste_light : Light (C.waste (k:=k) (d:=d)) := by
  refine ⟨?_,C.waste_pos,k*(d:ℝ),fun _ => min_le_left _ _⟩
  unfold waste
  fun_prop

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma waste_mean :
    (∫ A, C.waste A ∂stdGaussian (Grid k d)) ≤ 6*(k*(d:ℝ))/C.L := by
  have hi : Integrable (fun A => ‖A‖^2) (stdGaussian (Grid k d)) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  refine le_trans (integral_mono C.waste_light.integrable ((hi.const_mul 6).div_const C.L)
    (fun _ => min_le_right _ _)) ?_
  rw [integral_div,integral_const_mul,GatedEscapeGaussian.integral_norm_sq_stdGaussian,size,Nat.cast_mul]

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma tax_mean : k*(d:ℝ)/64 ≤ ∫ B, tax B ∂stdGaussian (Grid k d) := by
  let f (i : Fin k) (j : Fin d) (B : Grid k d) := spread (B i j)
  have hf (i j) : Light (f i j) :=
    ⟨by unfold f spread; fun_prop,fun _ => (spread_bounds _).1,1,fun _ => (spread_bounds _).2⟩
  have ht (i j) : 1/32 ≤ ∫ B, f i j B ∂stdGaussian (Grid k d) := by
    let v : Grid k d := embed i (EuclideanSpace.single j (1:ℝ))
    have hh : ‖v‖ = 1 := by simp [v]
    have hm := gaussian_projection v
    rw [hh,one_pow,Real.toNNReal_one] at hm
    have he := spread_cost
    rw [←hm,integral_map (by fun_prop) (by unfold spread; fun_prop)] at he
    simpa [v,embed_inner,EuclideanSpace.inner_single_left,f] using he
  change _ ≤ ∫ B, (∑ i, ∑ j, f i j B)/2 ∂stdGaussian (Grid k d)
  rw [integral_div,integral_finsetSum _ fun i _ => (light_sum (hf i)).integrable]
  simp_rw [integral_finsetSum _ (fun j _ => (hf _ j).integrable)]
  apply le_trans _ (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ht i j))) (by norm_num))
  simp
  exact le_of_eq (by ring)

end Scale

end LongTails.Proofs.PowerMarginPanel
