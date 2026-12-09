import LongTails.Proofs.SeparableLogisticRelay.ThermalFromZero
import LongTails.Proofs.SeparableLogisticRelay.ThermalInteriorScale
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedDataset

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution

lemma hard {p:Params} (hn:(p.n:ℕ)=3) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    {H c B η:ℝ} (cg:c=(p.R/p.γ)^2) (scale:p.ε*H^2=1) (hb:10^120≤H)
    (deep:10^10*exp (2*10^31)≤log H) (hc:H≤c) (cap:c≤H^4) (cold:c≤10^28*B)
    (hot:10^34*B≤c*log H) (rate:3*B=η*p.R^2):
    ∃D:Instance p,∀t≤⌊c*H/10^42⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  let δ:=10^28/c
  let j:=Nat.log 2 ⌊(H/10^30)/10^6⌋₊
  let T:ℝ:=2^j
  let M:=⌊c/10000⌋₊
  let N:=V (periods B)
  have hp:0<H:=by linarith only [hb]
  have cp:1≤c:=by linarith only [hc,hb]
  have dp:0<δ:=div_pos (by norm_num) (by linarith only [cp])
  obtain ⟨jp,big,heat,band,size,scaled,margin,prec,mm,round,site⟩:=scaling hb deep hc cap cold hot
  obtain ⟨x,siteX,live⟩:=from_zero j M jp big dp cp heat band size scaled margin prec mm
  let f:=frame N c δ B x
  let D:=SeparableLogisticMixedData.observations hn (lift f)
  let g:=p.γ/p.R
  have gpos:0<g:=div_pos gp rp
  have G:p.R*g=p.γ:=by dsimp only [g];field_simp
  have eq:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  have tp:0<T:=by dsimp only [T];positivity
  change 10^6*(B*δ)*T≤B at scaled
  change 1≤B*δ at heat
  change 1000*(B*δ)≤log T at band
  have tb:T≤B:=by nlinarith only [scaled,mul_le_mul_of_nonneg_right heat tp.le,tp]
  have lg:=log_le_log tp tb
  obtain ⟨nb,thin,b,_,_,_⟩:=resources big (by linarith only [lg,band,heat]) dp heat (by linarith only [lg,band,heat])
  have th:1000*N*δ≤1:=by change N*δ≤1/10^8 at thin;nlinarith only [thin]
  obtain ⟨cal,rad⟩:=dataset hn nb dp th b siteX margin rp gpos G eq
  obtain ⟨_,C,_,sp,_⟩:=geometry nb dp th b siteX margin
  change Coeff f at C
  have m:0≤(lift f).m:=by change 0≤1-f.a^2;nlinarith only [mul_self_le_mul_self (by linarith only [C.aa.1]:0≤f.a) C.aa.2]
  have denom:0<1+100*((B*δ)*T):=by nlinarith only [mul_le_mul_of_nonneg_right heat tp.le,tp]
  change 3*(1+100*((B*δ)*T))<H^2 at site
  have miss:3*p.ε<1/(1+100*((B*δ)*T)):=by
    rw [lt_div_iff₀ denom];nlinarith only [mul_lt_mul_of_pos_left site ep,scale]
  refine ⟨⟨D,cal,rad⟩,?_⟩
  apply Physical.pulse_misses hn f B η rp rate m sp.le
  intro t le;obtain ⟨a,q⟩:=live t (le.trans round);exact ⟨a,miss.trans_le q⟩

end LogisticUniformCollision.ShortSeed
