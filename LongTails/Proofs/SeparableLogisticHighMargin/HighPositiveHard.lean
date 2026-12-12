import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveShooting
import LongTails.Proofs.SeparableLogisticRelay.RelayContactLoss
namespace LogisticUniformCollision.HighBox
open Real Set Adjustable Param Replay LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticMixedData LongTails.Proofs.SeparableLogisticBlockShooting
set_option exponentiation.threshold 1024 in
lemma high_scale {p:Params} (n:(p.n:ℕ)=3) {H B c η:ℝ} (large:(10:ℝ)^100≤H) (lo:H≤c)
    (hot:c*log H≤10^36*B) (rp:0<p.R) (gp:0<p.γ) (cg:c=(p.R/p.γ)^2) (step:3*B=η*p.R^2)
    (risk:p.ε*H^2≤1):
    ∃D:Instance p, ∀t≤⌊c*H/10^62⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  obtain ⟨C⟩:=calendar large lo hot
  obtain ⟨hp,_,_,_,_⟩:=power_room large lo hot
  obtain ⟨duration,cap⟩:=HighBox.duration C large lo hot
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
  have positive:0<c:=hp.trans_le lo
  intro t ht
  have floorBound:(t:ℝ)≤c*H/10^62:=(by exact_mod_cast ht : (t:ℝ)≤(⌊c*H/10^62⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
  have early:t<S.N:=by change t<blocks c C.d;exact_mod_cast (show (t:ℝ)<(blocks c C.d:ℝ) by nlinarith only [floorBound,duration,mul_pos positive hp])
  have bound:=elapsed_lower S.K S.N
  obtain ⟨i,live⟩:=run t (by omega)
  exact ⟨i,covers.trans_le live⟩
end LogisticUniformCollision.HighBox
