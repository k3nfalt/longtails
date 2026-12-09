import LongTails.Proofs.GaussNewton.ConvexModels
import LongTails.Proofs.GaussNewtonMajorization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace GaussNewton.ConvexModels
open Set Metric
open scoped InnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def linearModel (h : Y → ℝ) (r : Y) (J : E →L[ℝ] Y) (x z : E) : ℝ := h (r+J (z-x))

theorem linearModel_convex {h : Y → ℝ} (hc : ConvexOn ℝ univ h) (r : Y)
    (J : E →L[ℝ] Y) (x : E) : ConvexOn ℝ univ (linearModel h r J x) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have hv : a • z+b • w-x = a • (z-x) + b • (w-x) := by
    obtain rfl : b = 1-a := by linarith
    module
  have he : r+J (a • z+b • w-x) = a • (r+J (z-x)) + b • (r+J (w-x)) := by
    rw [hv, map_add, map_smul, map_smul]
    obtain rfl : b = 1-a := by linarith
    module
  simpa only [linearModel, he] using hc.2 (mem_univ (r+J (z-x))) (mem_univ (r+J (w-x))) ha hb hab

theorem compositeModel {h : Y → ℝ} (hc : ConvexOn ℝ univ h) (hl : LipschitzWith 1 h)
    (F : E → Y) (J : E → E →L[ℝ] Y) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x, HasFDerivAt F (J x) x) (hJ : ∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖)
    (minor : ∀ x z, linearModel h (F x) (J x) x z ≤ h (F z)) :
    Model (h ∘ F) (fun x ↦ linearModel h (F x) (J x) x) L 0 := by
  refine ⟨fun x ↦ linearModel_convex hc _ _ _, by simpa using minor, ?_⟩
  intro x z
  have hl' (r s : Y) : |h r-h s| ≤ 1*‖r-s‖ := by
    simpa [Real.dist_eq,dist_eq_norm] using hl.dist_le_mul r s
  have hh := LongTails.Proofs.GaussNewtonMajorization.composite_majorization F J h hL
    zero_le_one hf hJ hl' x (z-x)
  simpa [linearModel] using hh

omit [InnerProductSpace ℝ E] in

theorem exists_prox [ProperSpace E] {m : E → ℝ} {K a : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hc : Continuous m) (hl : ∀ z w, m z - m w ≤ K*‖z-w‖) (v : E) :
    ∃ p, IsProx m a v p := by
  let R := 2*a*K
  let g (z : E) := a*m z + ‖z-v‖^2/2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hv := mem_closedBall_self (x := v) hR
  have hg : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨p,hp,hmin⟩ := (isCompact_closedBall v R).exists_isMinOn ⟨v,hv⟩ hg.continuousOn
  refine ⟨p,fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall v R
  · exact hmin hz
  · have hh : R < ‖z-v‖ := by simpa [mem_closedBall,dist_eq_norm] using hz
    have hvl := hl v z
    rw [norm_sub_rev v z] at hvl
    have hr : 0 ≤ ‖z-v‖*(‖z-v‖-2*a*K) := mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hh.le)
    apply (hmin hv).trans
    dsimp [g]
    simp
    nlinarith [mul_le_mul_of_nonneg_left hvl ha.le]

theorem linearModel_prox_exists [ProperSpace E] {h : Y → ℝ} (hl : LipschitzWith 1 h)
    (r : Y) (J : E →L[ℝ] Y) (x v : E) {a : ℝ} (ha : 0 < a) :
    ∃ p, IsProx (linearModel h r J x) a v p := by
  apply exists_prox ha (norm_nonneg J)
  · exact hl.continuous.comp (continuous_const.add (J.continuous.comp (continuous_id.sub continuous_const)))
  · intro z w
    have hh := hl.dist_le_mul (r+J (z-x)) (r+J (w-x))
    simp only [dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub,
      ←map_sub, sub_sub_sub_cancel_right] at hh
    exact (le_abs_self _).trans (hh.trans (J.le_opNorm _))

theorem prox_unique {m : E → ℝ} {a : ℝ} {v p q : E} (hm : ConvexOn ℝ univ m)
    (ha : 0 ≤ a) (hp : IsProx m a v p) (hq : IsProx m a v q) : p = q := by
  have h := three_point hm ha hp q
  have h' := hq p
  have he : ‖q-p‖ = 0 := by nlinarith [norm_nonneg (q-p)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp he)).symm

theorem prox_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {h : H → ℝ} {r : H}
    {J : E →L[ℝ] H} {x v p : E} {a : ℝ} (hm : ConvexOn ℝ univ h) (ha : 0 ≤ a)
    (hp : IsProx (linearModel h r J x) a v p) : p-v ∈ J.toLinearMap.adjoint.range := by
  rw [← LinearMap.orthogonal_ker]
  intro d hd
  change J d = 0 at hd
  have ht (b : E) (hb : J b = 0) : 0 ≤ ⟪p-v,b⟫_ℝ := by
    have h := three_point (linearModel_convex hm r J x) ha hp (p+b)
    have he : p+b-x = (p-x)+b := by abel
    have he' : p+b-v = (p-v)+b := by abel
    simp only [linearModel,he,he',map_add,hb,add_zero,add_sub_cancel_left,norm_add_sq_real] at h
    linarith
  have h1 := ht d hd
  have h2 := ht (-d) (by simp [hd])
  rw [inner_neg_right] at h2
  rw [real_inner_comm]
  exact le_antisymm (by linarith) h1

end GaussNewton.ConvexModels
