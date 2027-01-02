import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.FixedMain

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in
lemma fixed_point_in_ball (f : X → X) {r : ℝ} (hr : 0 ≤ r) (hz : ‖f 0‖ ≤ r/2)
    (hlip : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u-f v‖ ≤ ‖u-v‖/2) :
    ∃ x, ‖x‖ ≤ r ∧ f x=x := by
  let S := Metric.closedBall (0:X) r
  have mem (x : X) : x ∈ S ↔ ‖x‖ ≤ r := by simp [S]
  have zero : (0:X) ∈ S := (mem 0).mpr (by simpa using hr)
  have map : Set.MapsTo f S S := by
    intro x hx
    have dist := hlip x 0 ((mem x).mp hx) ((mem 0).mp zero)
    rw [sub_zero] at dist
    exact (mem _).mpr (by linarith only [dist,hz,(mem x).mp hx,norm_sub_norm_le (f x) (f 0)])
  have contract : ContractingWith (1/2) (map.restrict f S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x.val) (f y.val) ≤ ((1/2:NNReal):ℝ)*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]; norm_num
    linarith only [hlip x y ((mem _).mp x.property) ((mem _).mp y.property)]
  obtain ⟨x,hx,fix,_⟩ := contract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete map
    zero (edist_ne_top _ _)
  exact ⟨x,(mem _).mp hx,fix⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.FixedMain
