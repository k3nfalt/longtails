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

lemma solve (L : Y→ₗ[ℝ]X) (F : X→Y) (e : Y) {K D r : ℝ} (hK : 0≤K) (hr : 0≤r)
    (hKD : K*D≤1/2) (hl : ∀ y,‖L y‖≤K*‖y‖) (hz : F 0=0) (he : K*‖e‖≤r/2)
    (hF : ∀ u v,‖u‖≤r → ‖v‖≤r → ‖F u-F v‖≤D*‖u-v‖) :
    ∃ x,‖x‖≤r ∧ x=L (e-F x) := by
  let f (u : X) := L (e-F u)
  have atZero : ‖f 0‖ ≤ r/2 := by simpa [f,hz] using (hl e).trans he
  obtain ⟨x,hx,fix⟩ := fixed_point_in_ball f hr atZero (by
    intro u v hu hv
    have h := hF u v hu hv
    dsimp only [f]
    rw [← map_sub,show e-F u-(e-F v) = -(F u-F v) by abel]
    have ll := hl (-(F u-F v))
    rw [norm_neg] at ll
    nlinarith only [ll,mul_le_mul_of_nonneg_left h hK,mul_le_mul_of_nonneg_right hKD (norm_nonneg (u-v))])
  exact ⟨x,hx,fix.symm⟩

omit [CompleteSpace X] in
lemma response (L : Y→ₗ[ℝ]X) (F : X→Y) (e e' : Y) {K D r : ℝ} (hK : 0≤K)
    (hKD : K*D≤1/2) (hl : ∀ y,‖L y‖≤K*‖y‖)
    (hF : ∀ u v,‖u‖≤r → ‖v‖≤r → ‖F u-F v‖≤D*‖u-v‖)
    (x x' : X) (hx : ‖x‖≤r) (hx' : ‖x'‖≤r)
    (hf : x=L (e-F x)) (hf' : x'=L (e'-F x')) : ‖x-x'‖≤2*K*‖e-e'‖ := by
  have h := hl ((e-e')-(F x-F x'))
  have hz : (e-e')-(F x-F x')=(e-F x)-(e'-F x') := by abel
  rw [show L ((e-e')-(F x-F x'))=x-x' by rw [hz,map_sub,←hf,←hf']] at h
  have hh := (norm_sub_le (e-e') (F x-F x')).trans (add_le_add le_rfl (hF x x' hx hx'))
  nlinarith only [h,mul_le_mul_of_nonneg_left hh hK,mul_le_mul_of_nonneg_right hKD (norm_nonneg (x-x'))]

end LongTails.Proofs.SeparableLogisticExtremeMargin.FixedMain
