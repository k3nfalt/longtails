import LongTails.Proofs.PowerMarginArray
import LongTails.Proofs.PowerMarginHash

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSlots

open PowerMarginArray PowerMarginHash

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {d l : ℕ}

open Classical in
noncomputable def put (e : ι ↪ ν) : Vec ι →ₗ[ℝ] Vec ν where
  toFun z := ∑ i, EuclideanSpace.single (e i) (z i)
  map_add' x y := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ext j
    simp; split <;> simp
  map_smul' c x := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    ext j
    simp

lemma project (e : ι ↪ ν) (x : Vec ι) (y : Vec ν) :
    ⟪put e x,y⟫ = ∑ i, x i * y (e i) := by
  classical
  simp [put,sum_inner,EuclideanSpace.inner_single_left]

omit [Fintype ν] in
lemma cell (e : ι ↪ ν) (x : Vec ι) (i : ι) : put e x (e i) = x i := by
  classical
  simp [put,Pi.single_apply]

noncomputable def inject (e : ι ↪ ν) : Vec ι →ₗᵢ[ℝ] Vec ν where
  toLinearMap := put e
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    change ⟪put e x,put e x⟫ = _
    rw [project]
    simp only [cell,PiLp.inner_apply,Real.inner_apply]

lemma separate (e : ι ↪ ν) (f : κ ↪ ν) (h : ∀ i j, e i ≠ f j) (x : Vec ι) (y : Vec κ) :
    ⟪inject e x,inject f y⟫ = 0 := by
  classical
  change ⟪put e x,put f y⟫ = 0
  rw [project]
  exact sum_eq_zero fun i _ => by simp [put,h]

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma gaussian (J : V →ₗᵢ[ℝ] E) :
    (stdGaussian E).map (LinearMap.adjoint J.toLinearMap) = stdGaussian V := by
  apply Measure.ext_of_charFun
  funext t
  have hm := (LinearMap.adjoint J.toLinearMap).continuous_of_finiteDimensional.measurable
  rw [charFun_apply, integral_map hm.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [LinearMap.adjoint_inner_left]
  change charFun (stdGaussian E) (J t) = _
  rw [charFun_stdGaussian,charFun_stdGaussian,J.norm_map]

end LongTails.Proofs.PowerMarginSlots
