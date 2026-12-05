import LongTails.Proofs.SeparableLogisticExtremeMargin.TraceResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticWarmTransition LongTails.Proofs.SeparableLogisticPhysicalCurvature
open LongTails.Proofs LongTails.Proofs.SeparableLogisticPhysicalInverse LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse
open scoped RealInnerProductSpace
variable {k : ℕ}

lemma active_curvature (F : Model k) (x : ℕ→Node F) (t : ℕ) (hm : Move F (x t) (x (t+1))) :
    (2:ℝ)^16 ≤ F.b*(d F x t (x (t+1)).p) := by
  let a := (x (t+1)).p
  let v := x (t+1)
  have hroom := F.env.room a.1
  change 2^20 ≤ F.b^2*F.w a.1 at hroom
  have hA : F.b*F.w a.1/4 ≤ (x t).Y a := SeparableLogisticWarmState.amplitude F.env (x t).state hm.chosen
  have hM : F.b*F.w a.1/8 ≤ mass F v a := by linarith only [hA,hm.lower]
  have hp : 0 < mass F v a := mul_pos (F.positive a) (Real.sigmoid_pos _)
  have hC := hm.upper.trans (amplitude_cap F (x t) a)
  have hH : 1/2≤1-mass F v a/F.m a := by
    have z := (div_le_iff₀ (F.positive a)).mpr (show mass F v a≤1/2*F.m a by linarith only [hC])
    linarith only [z]
  have he : d F x t a=mass F v a*(1-mass F v a/F.m a) := by
    dsimp only [d,curvature,LongTails.Proofs.SeparableLogisticSecants.slope]
    rw [scores F (x (t+1)) a]
    have hr : mass F v a/F.m a=Real.sigmoid (-(score F v a)) := by dsimp only [mass,score]; field_simp [(F.positive a).ne']
    rw [hr];dsimp only [mass,score,v];ring
  have hc := mul_le_mul_of_nonneg_left hH hp.le
  rw [he]
  change 2^16≤F.b*(mass F v a*(1-mass F v a/F.m a))
  nlinarith only [mul_le_mul_of_nonneg_left hc F.hb.le,mul_le_mul_of_nonneg_left hM F.hb.le,hroom]

lemma transverse (F : Model k) (x : ℕ→Node F) (t : ℕ) (hm : Move F (x t) (x (t+1))) {ρ : ℝ}
    (hρ : ρ^2∈Set.Ioc (0:ℝ) 1) : 3≤ ((1/128:ℝ)^2/ρ^2)*(∑ i,d F x t i) := by
  have H := active_curvature F x t hm
  have hp (i : Site k) : 0≤d F x t i := mul_nonneg (F.positive i).le (LongTails.Proofs.SeparableLogisticSecants.positive _).le
  have hs := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => d F x t i) (fun i _ => hp i) (Finset.mem_univ (x (t+1)).p)
  have H' := (mul_le_of_le_one_left (hp (x (t+1)).p) (show F.b≤1 by linarith only [F.small]))
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ.1]
  nlinarith only [hρ.2,H,H',hs]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
