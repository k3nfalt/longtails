import LongTails.Proofs.SeparableLogisticRelay.WideThermalFromZero
import LongTails.Proofs.SeparableLogisticRelay.WideThermalPrice
import LongTails.Proofs.SeparableLogisticRelay.ThermalInteriorScale
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedDataset

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution

lemma wide_hard {p:Params} (hn:(p.n:ℕ)=3) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    {c B η:ℝ} (cg:c=(p.R/p.γ)^2) (scale:p.ε*c^2≤1) (bigC:10^120≤c)
    (deep:10^10*exp (2*10^31)≤log c) (cold:c≤10^28*B)
    (hot:10^34*B≤c*log c) (temp:2000≤log (B*(10^28/c))) (rate:3*B=η*p.R^2):
    ∃D:Instance p,∀t≤⌊c^2*log (B*(10^28/c))/10^36⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  let δ:=10^28/c
  let β:=B*δ
  let j:=Nat.log 2 ⌊(c/10^30)/10^6⌋₊
  let T:ℝ:=2^j
  let M:=⌊c/10000⌋₊
  let N:=V (periods B)
  have cp:1≤c:=by linarith only [bigC]
  have cpos:0<c:=by linarith only [cp]
  have dp:0<δ:=div_pos (by norm_num) cpos
  have cap:c≤c^4:=by calc c=c^1:=by ring
                           _≤c^4:=pow_le_pow_right₀ cp (by decide)
  obtain ⟨_,big,heat,band,size,scaled,margin,prec,mm,_,_⟩:=scaling bigC deep le_rfl cap cold hot
  have tp:0<T:=by dsimp only [T];positivity
  have bp:0<B:=by linarith only [big]
  change 1≤β at heat
  change 10^6*β*T≤B at scaled
  change 1000*β≤log T at band
  have tu:1600*T≤B:=by nlinarith only [scaled,mul_le_mul_of_nonneg_right heat tp.le,tp]
  obtain ⟨x,siteX,live⟩:=wide_from_zero M big dp cp tp heat band size tu margin prec temp mm
  have pitch:c*δ=10^28:=by dsimp only [δ];field_simp
  have du:δ≤1/100:=by dsimp only [δ];apply (div_le_iff₀ cpos).mpr;linarith only [bigC]
  obtain ⟨round,site⟩:=Balanced.Wide.price bigC bp pitch dp du (rfl : B*δ=β) temp hot
  let f:=frame N c δ B x
  let D:=SeparableLogisticMixedData.observations hn (lift f)
  let g:=p.γ/p.R
  have gpos:0<g:=div_pos gp rp
  have G:p.R*g=p.γ:=by dsimp only [g];field_simp
  have eq:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  have tb:T≤B:=by linarith only [tu,tp]
  have lg:=log_le_log tp tb
  obtain ⟨nb,thin,b,_,_,_⟩:=resources big (by linarith only [lg,band,heat]) dp heat (by linarith only [lg,band,heat])
  have th:1000*N*δ≤1:=by change N*δ≤1/10^8 at thin;nlinarith only [thin]
  obtain ⟨cal,rad⟩:=dataset hn nb dp th b siteX margin rp gpos G eq
  obtain ⟨_,C,_,sp,_⟩:=geometry nb dp th b siteX margin
  change Coeff f at C
  have m:0≤(lift f).m:=by change 0≤1-f.a^2;nlinarith only [mul_self_le_mul_self (by linarith only [C.aa.1]:0≤f.a) C.aa.2]
  have denom:0<1+100*B*exp (β/100+1):=by positivity
  have miss:3*p.ε<1/(1+100*B*exp (β/100+1)):=by
    rw [lt_div_iff₀ denom];nlinarith only [mul_lt_mul_of_pos_left site ep,scale]
  refine ⟨⟨D,cal,rad⟩,?_⟩
  apply Physical.pulse_misses hn f B η rp rate m sp.le
  intro t le;obtain ⟨a,q⟩:=live t (le.trans round);exact ⟨a,miss.trans_le q⟩

end LogisticUniformCollision.ShortSeed
