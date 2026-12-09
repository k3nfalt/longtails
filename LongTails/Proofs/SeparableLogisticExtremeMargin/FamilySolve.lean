import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.FixedMain

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma solve (L : Y→ₗ[ℝ]X) (F : X→Y) (e : Y) {K D r : ℝ} (hK : 0≤K) (hr : 0≤r)
    (hKD : K*D≤1/2) (hl : ∀ y,‖L y‖≤K*‖y‖) (hz : F 0=0) (he : K*‖e‖≤r/2)
    (hF : ∀ u v,‖u‖≤r → ‖v‖≤r → ‖F u-F v‖≤D*‖u-v‖) :
    ∃ x,‖x‖≤r ∧ x=L (e-F x) := by
  let S := Metric.closedBall (0:X) r
  have hs (u : X) : u∈S ↔ ‖u‖≤r := by simp only [S,Metric.mem_closedBall,dist_zero_right]
  have hzero : (0:X)∈S := (hs _).mpr (by simpa only [norm_zero] using hr)
  let : Nonempty S := ⟨⟨0,hzero⟩⟩
  let : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let f := fun u => L (e-F u)
  have mono (u v : S) : ‖f u.val-f v.val‖≤(1/2)*‖u.val-v.val‖ := by
    have h := hF u v ((hs _).mp u.property) ((hs _).mp v.property)
    dsimp only [f];rw [←map_sub,show e-F u.val-(e-F v.val)= -(F u.val-F v.val) by abel]
    have ll := hl (-(F u.val-F v.val));rw [norm_neg] at ll
    nlinarith only [ll,mul_le_mul_of_nonneg_left h hK,mul_le_mul_of_nonneg_right hKD (norm_nonneg (u.val-v.val))]
  have closed (x : S) : f x.val∈S := by
    apply (hs _).mpr
    have a := mono x ⟨0,hzero⟩
    change ‖f x.val-f 0‖≤1/2*‖x.val-0‖ at a
    have z : f 0=L e := by simp [f,hz]
    rw [z,sub_zero] at a
    have b := norm_add_le (f x.val-L e) (L e);rw [sub_add_cancel] at b
    linarith only [a,b,he,hl e,(hs _).mp x.property]
  let f' : S→S := fun x => ⟨f x.val,closed x⟩
  have hb : ContractingWith (1/2) f' := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (f u.val) (f v.val)≤_ *dist u.val v.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using mono u v
  let x := hb.fixedPoint f'
  exact ⟨x.val,(hs _).mp x.property,(congrArg Subtype.val hb.fixedPoint_isFixedPt).symm⟩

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
