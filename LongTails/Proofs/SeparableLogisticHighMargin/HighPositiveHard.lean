import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveShooting
import LongTails.Proofs.SeparableLogisticRelay.AdjustableColdJoin
import LongTails.Proofs.SeparableLogisticRelay.RelayContactLoss
namespace LogisticUniformCollision.HighBox
open Real Set Adjustable Param Replay LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticMixedData LongTails.Proofs.SeparableLogisticBlockShooting
set_option exponentiation.threshold 1024 in
lemma high_scale {p:Params} (n:(p.n:ℕ)=3) {H B c η:ℝ} (large:(10:ℝ)^200≤H) (price:H^2≤10^45*c)
    (hot:c≤10^28*B) (rp:0<p.R) (gp:0<p.γ) (cg:c=(p.R/p.γ)^2) (step:3*B=η*p.R^2)
    (risk:p.ε*H^2≤1):
    ∃D:Instance p, ∀t≤⌊c*H/10^20⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  obtain ⟨C⟩:=calendar large price hot
  obtain ⟨hp,big,hc,_,_⟩:=power_room large price hot
  obtain ⟨duration,cap⟩:=HighBox.duration C large price hot
  let S:Scene:=⟨B,c,1/B^4,C.d,C.J,C.m,C.j,pairCount C.d,blocks c C.d,C.schedule,C.temperature,
    (fun _ band=>align C.schedule.positive C.schedule.small band),cap⟩
  obtain ⟨x,run⟩:=S.full_run
  let f:=S.f x;let g:=p.γ/p.R
  have gg:0<g:=div_pos gp rp;have rg:p.R*g=p.γ:=by dsimp only [g];field_simp
  have gscale:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  have facts:=prepared S.embed S.init x
  have e:Env B (1/B^4) f:=S.env x
  have mg:100≤c*f.δ:=facts.room
  obtain ⟨hm,hs,_,exactMargin,exactRadius⟩:=data n mg e.delta.1 (by linarith only [e.delta.2]) e.band rp gg rg gscale
  refine ⟨⟨observations n (lift f),exactMargin,exactRadius⟩,?_⟩
  apply Physical.pulse_misses n f B η rp step hm hs.le
  have band:f.δ∈Icc (99*C.d/100) (101*C.d/100):=facts.angle
  have covers:3*p.ε<f.δ/100:=by
    have base:1≤C.d*H:=(div_le_iff₀ hp).mp C.useful
    have lower:99/100≤f.δ*H:=by nlinarith only [mul_le_mul_of_nonneg_right band.1 hp.le,base]
    have strict:3*p.ε*H^2<(f.δ/100)*H^2:=by nlinarith only [risk,mul_le_mul_of_nonneg_right lower hp.le,large]
    exact lt_of_mul_lt_mul_right (by nlinarith only [strict] : (3*p.ε)*H^2<(f.δ/100)*H^2) (sq_nonneg H)
  have positive:0<c:=by nlinarith only [hc,hp]
  intro t ht
  have floorBound:(t:ℝ)≤c*H/10^20:=(by exact_mod_cast ht : (t:ℝ)≤(⌊c*H/10^20⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
  have early:t<S.N:=by change t<blocks c C.d;exact_mod_cast (show (t:ℝ)<(blocks c C.d:ℝ) by nlinarith only [floorBound,duration,mul_pos positive hp])
  have bound:=elapsed_lower S.K S.N
  obtain ⟨i,live⟩:=run t (by omega)
  exact ⟨i,covers.trans_le live⟩
set_option exponentiation.threshold 1024 in
lemma all_steps {p:Params} (n:(p.n:ℕ)=3) {H η:ℝ} (positive:0<η) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    (scale:p.ε*H^2=1) (large:(10:ℝ)^200≤H) (price:H^2≤10^45*(p.R/p.γ)^2):
    let c:=(p.R/p.γ)^2
    ∀t:ℕ,(t:ℝ)≤c*H/10^97 → ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  intro c t pay;let B:=η*p.R^2/3
  have bp:0<B:=by dsimp only [B];positivity
  have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
  have step:3*B=η*p.R^2:=by dsimp only [B];ring
  have hp:0<H:=by linarith only [large]
  change H^2≤10^45*c at price
  by_cases cold:10^28*B≤c
  · exact cold_data n rp gp ep hp rfl ((by norm_num :(2:ℝ)^640≤10^200).trans large)
      (by nlinarith only [price,mul_le_mul_of_nonneg_right large hp.le,hp]) cold bp step scale t pay
  · obtain ⟨D,miss⟩:=high_scale n large price (le_of_not_ge cold) rp gp rfl step scale.le
    exact ⟨D,miss t (Nat.le_floor (by nlinarith only [pay,mul_pos cp hp]))⟩
end LogisticUniformCollision.HighBox
