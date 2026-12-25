import LongTails.Proofs.RelativeSharpExposure
import LongTails.Setups.RelativeSharp

open scoped RealInnerProductSpace
open OracleTemplate MeasureTheory

namespace LongTails.Proofs.RelativeSharpHardness

open RelativeSharpFacet RelativeSharpChain RelativeSharpInstance SharpChainGeometry
  LongTails.Setups.RelativeSharp

variable (p : Params) {β : ℝ} (T : Tuning p.α β)
  (u : ℕ → EuclideanSpace ℝ (Fin p.d)) (k : ℕ)

noncomputable def hard (x : EuclideanSpace ℝ (Fin p.d)) :=
  p.L * obj T u p.D k (x - p.x0)

noncomputable def response (x : EuclideanSpace ℝ (Fin p.d)) :=
  p.L • oracle T u p.D k (x - p.x0)

noncomputable def answers : Oracle (spec.Query p) (spec.Reply p) where
  answer _ q _ := response p T u k q.2

variable {u k} (F : Frame u k) (hL : 0 < p.L) (hD : 0 < p.D)
  (hμ : (p.α + β) * p.L = p.μ)

include F hD in
lemma zero : hard p T u k (p.x0 + target u (16 * β) p.D k) = 0 := by
  rw [hard, add_sub_cancel_left, minimum T F hD, mul_zero]

include hL hμ in
lemma sharp (x : EuclideanSpace ℝ (Fin p.d)) :
    p.μ * ‖x - (p.x0 + target u (16 * β) p.D k)‖ ≤ hard p T u k x := by
  rw [← sub_sub, hard, ← hμ]
  linarith only [mul_le_mul_of_nonneg_left (growth T u p.D k (x - p.x0)) hL.le]

include F hL hD hμ in
lemma admissible : spec.admissible p (hard p T u k) (answers p T u k) := by
  let g := fun x => p.L • subgrad T u p.D k (x - p.x0)
  let z := p.x0 + target u (16 * β) p.D k
  have hs (x y) : hard p T u k x + ⟪g x, y - x⟫ ≤ hard p T u k y := by
    have h := (valid T F hD (x - p.x0)).2.2 (y - p.x0)
    rw [sub_sub_sub_cancel_right] at h
    unfold hard g
    rw [real_inner_smul_left, ← mul_add]
    exact mul_le_mul_of_nonneg_left h hL.le
  have hn (x) : ‖g x‖ ≤ p.L := by
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    exact mul_le_of_le_one_right hL.le (valid T F hD _).1
  have hμ' : 0 < p.μ := hμ ▸ mul_pos (add_pos_of_nonneg_of_pos T.hα T.hβ) hL
  have hz : IsMinOn (hard p T u k) Set.univ z := by
    apply isMinOn_univ_iff.mpr
    intro x
    rw [show hard p T u k z = 0 from zero p T F hD]
    exact (mul_nonneg hμ'.le (norm_nonneg _)).trans (sharp p T hL hμ x)
  refine ⟨SharpChainLowerBound.convexOn_of_subgradient _ _ hs, ?_, ⟨z, hz, ?_⟩, ?_,
    response p T u k, ?_, fun _ _ _ => rfl⟩
  · intro x y
    have h := lipschitz_of_subgradient _ _ _ hs hn x y
    rw [norm_sub_rev] at h
    exact abs_le.mpr ⟨by linarith, lipschitz_of_subgradient _ _ _ hs hn y x⟩
  · unfold z
    rw [sub_add_cancel_left, norm_neg, length T F hD]
  · intro x
    refine ⟨z, hz, ?_⟩
    rw [show hard p T u k z = 0 from zero p T F hD, sub_zero]
    exact sharp p T hL hμ x
  · intro x
    refine ⟨g x, hs x, ?_⟩
    unfold response g
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hL, mul_left_comm p.α]
    exact mul_le_mul_of_nonneg_left (valid T F hD _).2.1 hL.le

include F hL hD hμ in
lemma loss (x : EuclideanSpace ℝ (Fin p.d)) :
    Metric.infDist x {z | IsMinOn (hard p T u k) Set.univ z} =
      ‖x - p.x0 - target u (16 * β) p.D k‖ := by
  let z := p.x0 + target u (16 * β) p.D k
  have hz : hard p T u k z = 0 := zero p T F hD
  have hμ' : 0 < p.μ := hμ ▸ mul_pos (add_pos_of_nonneg_of_pos T.hα T.hβ) hL
  have he : {y | IsMinOn (hard p T u k) Set.univ y} = {z} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_univ_iff]
    constructor
    · intro h
      have hl : p.μ * ‖y - z‖ ≤ hard p T u k y := sharp p T hL hμ y
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith [h z] : p.μ * ‖y - z‖ ≤ 0) hμ')
        (norm_nonneg _)))
    · rintro rfl w
      rw [hz]
      exact (mul_nonneg hμ'.le (norm_nonneg _)).trans (sharp p T hL hμ w)
  rw [he, Metric.infDist_singleton, dist_eq_norm, sub_sub]

end LongTails.Proofs.RelativeSharpHardness
