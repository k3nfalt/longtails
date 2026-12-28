import LongTails.Algorithms.JointLogistic
import Mathlib.MeasureTheory.Measure.Real
import LongTails.Proofs.MeanLogisticExecution
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

open LongTails.Algorithms.JointLogistic

def stretch (x : Point p) (J : ℝ) : Point p →ₗ[ℝ] Point p :=
  LinearMap.id + (innerₗ _ x).smulRight (J • x)

lemma stretch_det (x : Point p) (J : ℝ) :
    LinearMap.det (stretch x J) = 1 + J * ‖x‖^2 := by
  let b := (EuclideanSpace.basisFun (Fin p.d) ℝ).toBasis
  have eq : LinearMap.toMatrix b b (stretch x J) = 1 +
      Matrix.replicateCol Unit (fun i => J * x i) * Matrix.replicateRow Unit (fun j => x j) := by
    ext i j
    simp [LinearMap.toMatrix_apply, b, stretch, Matrix.mul_apply, Matrix.one_apply,
      EuclideanSpace.inner_single_right, mul_comm, mul_assoc]
  rw [← LinearMap.det_toMatrix b,eq,Matrix.det_one_add_replicateCol_mul_replicateRow,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]

lemma image_bound {S B : Set (Point p)} (hb : vol p B ≠ ∞)
    {F : Point p → Point p} (maps : Set.MapsTo F S B)
    {x : Point p} {J C : ℝ} (jp : 0 ≤ J) (cp : 0 ≤ C)
    (lip : ∀ v ∈ S, ∀ w ∈ S, ‖stretch x J (v-w)‖ ≤ C * ‖F v - F w‖) :
    (1 + J*‖x‖^2) * (vol p).real S ≤ C^(p.d:ℕ) * (vol p).real B := by
  classical
  let G := fun z => stretch x J (Function.invFunOn F S z)
  let k : ℝ≥0 := ⟨C,cp⟩
  have h : LipschitzOnWith k G (F '' S) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    have a := Function.invFunOn_pos (f := F) (s := S) (b := F v) ⟨v,hv,rfl⟩
    have b := Function.invFunOn_pos (f := F) (s := S) (b := F w) ⟨w,hw,rfl⟩
    have e := lip _ a.1 _ b.1
    rw [a.2,b.2,map_sub] at e
    rw [dist_eq_norm,dist_eq_norm]
    exact e
  have sub : stretch x J '' S ⊆ G '' (F '' S) := by
    rintro _ ⟨v,hv,rfl⟩
    have a := Function.invFunOn_pos (f := F) (s := S) (b := F v) ⟨v,hv,rfl⟩
    refine ⟨F v,⟨v,hv,rfl⟩,?_⟩
    have e := lip _ a.1 _ hv
    rw [a.2,sub_self,norm_zero,mul_zero,map_sub] at e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  have v : vol p (stretch x J '' S) ≤
      (k : ℝ≥0∞)^(finrank ℝ (Point p)) * vol p B := by
    have u := h.hausdorffMeasure_image_le
      (d := (finrank ℝ (Point p) : ℝ)) (by positivity)
    rw [ENNReal.rpow_natCast] at u
    exact (measure_mono sub).trans (u.trans (mul_le_mul_right
      (measure_mono maps.image_subset) _))
  rw [Measure.addHaar_image_linearMap, stretch_det,abs_of_nonneg (by positivity)] at v
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hb) v
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1+J*‖x‖^2),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    show finrank ℝ (Point p) = (p.d:ℕ) by simp [Point]] at e
  exact e

lemma cover_bound {ι : Type} [Fintype ι] {S : Set (Point p)} (_hs : vol p S ≠ ∞)
    (tag : Point p → ι) (b : ℝ)
    (h : ∀ i, (vol p).real {v ∈ S | tag v = i} ≤ b) :
    (vol p).real S ≤ Fintype.card ι * b := by
  let U := fun i => {v ∈ S | tag v = i}
  have e : S = ⋃ i, U i := by ext; simp [U]
  have a := measureReal_iUnion_fintype_le (μ := vol p) U
  rw [← e] at a
  exact a.trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp))

lemma pack {ι : Type} [Fintype ι] {S B : Set (Point p)} (hB : vol p B ≠ ∞)
    (hs : MeasurableSet S) (v : ι → Point p)
    (cover : ∀ z i, z + v i ∈ S → z ∈ B)
    (sep : ∀ z i j, z + v i ∈ S → z + v j ∈ S → i = j) :
    Fintype.card ι * (vol p).real S ≤ (vol p).real B := by
  let U := fun i => (fun z => z + v i) ⁻¹' S
  have dis : Pairwise (fun i j => Disjoint (U i) (U j)) := fun i j h =>
    Set.disjoint_left.mpr fun z a b => h (sep z i j a b)
  have sub (i) : U i ⊆ B := fun z h => cover z i h
  have h := measureReal_mono (Set.iUnion_subset sub) hB
  rw [measureReal_iUnion_fintype dis (fun i => hs.preimage (by fun_prop))
    (fun i => measure_ne_top_of_subset (sub i) hB)] at h
  simpa [U,measureReal_def,measure_preimage_add_right] using h

lemma finite_ball (p : Params) (D : ℝ) :
    vol p (Metric.closedBall 0 D) ≠ ∞ := measure_closedBall_lt_top.ne

lemma divide_pack {S B : Set (Point p)} {q K : ℝ}
    (qp : 0 < q) (kp : 0 < K)
    (h : q*K*(vol p).real S ≤ (vol p).real B) :
    (vol p).real S ≤ (vol p).real B/q/K := by
  rw [le_div_iff₀ kp, le_div_iff₀ qp]
  linarith only [h]

end

end LongTails.Proofs.MeanLogistic
