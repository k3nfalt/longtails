import LongTails.Algorithms.SeparableLogisticThermalRate
import LongTails.Proofs.SeparableLogisticThermalComparison
import LongTails.Proofs.SeparableLogisticThermalHorizon
import LongTails.Proofs.SeparableLogisticTripleComplexity
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticThermalTuning

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticThermalRate
open SeparableLogisticExecution

lemma hit {p : Params} (D : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<Real.log 2) (guard : regime p) :
    let c := (p.R/p.γ)^2
    let H := 1/Real.sqrt p.ε
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[⌈c*min (2144*H)
      (2^62*c*(1+Real.log (max 1 (H/c))))⌉₊] 0)≤p.ε := by
  intro c H
  let G:=1+Real.log (max 1 (H/c))
  obtain ⟨hn,margin,large⟩ := guard
  have n3 : (p.n:ℝ)=3 := by exact_mod_cast hn
  have hp : 0<H := by dsimp only [H];positivity
  have hnH : (p.n:ℝ)≤H := n3 ▸ large
  have cp : 0<c := by linarith only [margin]
  have cmp := SeparableLogisticThermalComparison.wide (H:=H) cp
  have norm : H^2*p.ε=1 := by dsimp only [H];rw [div_pow,Real.sq_sqrt ep.le];field_simp
  change 0<(if 2144*H≤2^62*c*G then H/p.R^2 else if 32^64≤4*c ∧ H≤(4*c)^2 then (H^2/(4*c))*(p.n:ℝ)/p.R^2
    else LongTails.Algorithms.SeparableLogisticThreeSampleRate.rate p) ∧ _
  by_cases small : 2144*H≤2^62*c*G
  · have tune : rate p=H/p.R^2 := ite_eq_left small
    rw [ite_eq_left small,tune,min_eq_left small,show c*(2144*H)=2144*c*H by ring]
    obtain ⟨j,jb,ok⟩ := SeparableLogisticStableTail.stable_horizon D gp ep
    rw [max_eq_right hnH] at jb ok
    exact ⟨by positivity,stopped_reaches D.val _ jb ok⟩
  have active := lt_of_not_ge small
  have above := cmp.2 active
  have low : 4*c<H := by linarith only [above,cp]
  rw [ite_eq_right small,min_eq_right active.le]
  by_cases mid : 32^64≤4*c ∧ H≤(4*c)^2
  · let B:=H^2/(4*c)
    have tune : rate p=B*(p.n:ℝ)/p.R^2 := by
      change (if 2144*H≤2^62*c*G then _ else if 32^64≤4*c ∧ H≤(4*c)^2 then _ else _)=_
      rw [ite_eq_right small,ite_eq_left mid]
    rw [ite_eq_left mid,tune]
    obtain ⟨lb,ub,cal,price⟩ := SeparableLogisticThermalComparison.middle cp low mid.2 norm
    obtain ⟨j,jb,ok⟩ := SeparableLogisticThermalHorizon.upper D rp gp ep hn (4*c) B rfl mid.1 lb ub cal
    exact ⟨by positivity,stopped_reaches D.val _ (jb.trans (Nat.ceil_mono price)) ok⟩
  have tune : rate p=LongTails.Algorithms.SeparableLogisticThreeSampleRate.rate p := by
    change (if 2144*H≤2^62*c*G then _ else if 32^64≤4*c ∧ H≤(4*c)^2 then _ else _)=_
    rw [ite_eq_right small,ite_eq_right mid]
  rw [ite_eq_right mid,tune]
  have bounds : let L:=Real.log (1/p.ε)
      1≤L ∧ 2*Real.log c+16≤L ∧ 2^20*c^2*L≤c*(2^62*c*G) := by
    by_cases big : 32^64≤4*c
    · exact SeparableLogisticThermalComparison.far big hp ep (lt_of_not_ge (fun h => mid ⟨big,h⟩)) norm
    exact SeparableLogisticThermalComparison.compact (by linarith only [margin]) (le_of_not_ge big) above ep norm
  obtain ⟨enough,accurate,price⟩ := bounds
  obtain ⟨_,_,cap⟩ := SeparableLogisticThreeSampleScale.cost rp gp ep eu margin enough accurate
  obtain ⟨pos,ok⟩ := SeparableLogisticTripleComplexity.hit D hn gp ep eu
  exact ⟨pos,SeparableLogisticAccuracyRange.stopped_later _ _ (cap.trans (Nat.ceil_mono price)) ok⟩

end LongTails.Proofs.SeparableLogisticThermalTuning
