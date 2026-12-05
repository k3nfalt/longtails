import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveThermal
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm Adjustable
structure Calibrated (B c H:ℝ) where
  J:ℕ
  m:ℕ
  j:ℕ
  d:ℝ
  schedule:Schedule B c (1/B^4) J m j d
  useful:1/H≤d
  scale:d≤10^7/H
  temperature:exp (-(B*(d/200000)))≤1/B^4
lemma calendar {B c H:ℝ} (large:(10:ℝ)^200≤H) (price:H^2≤10^45*c) (heat:c≤10^28*B):Nonempty (Calibrated B c H):=by
  obtain ⟨hp,bb,hc,hB,thermal⟩:=power_room large price heat
  have bp:0<B:=by linarith only [bb]
  have cp:0<c:=by nlinarith only [hc,hp]
  let i:=⌊H/10^8⌋₊;let J:=25*i;let m:=29*i-1;let j:=⌊c/10^8⌋₊;let M:=total J
  have iq:(i:ℝ)≤H/10^8:=Nat.floor_le (by positivity)
  have ir:H/10^8<(i:ℝ)+1:=Nat.lt_floor_add_one _
  have jq:(j:ℝ)≤c/10^8:=Nat.floor_le (by positivity)
  have jr:c/10^8<(j:ℝ)+1:=Nat.lt_floor_add_one _
  have ip:0 < i :=by
    by_contra! bad
    have z:i=0:=by omega
    rw [z] at ir;norm_num at ir;linarith only [large,ir]
  have mt:(m:ℝ)=29*(i:ℝ)-1:=by dsimp only [m];rw [Nat.cast_sub (by omega)];push_cast;ring
  have dt:M=100*(i:ℝ)+5/2:=by dsimp only [M,total,J];push_cast;ring
  have big:1000≤M:=by nlinarith only [dt,ir,large]
  have ml:H/10^7≤M:=by nlinarith only [dt,ir,large]
  have mu:M≤H/10^5:=by nlinarith only [dt,iq,large]
  have mp:0<M:=by linarith only [big]
  obtain ⟨d,band,r⟩:=angle_root (c:=c) big (by nlinarith only [mu,hc,hp])
  have ds:1/H≤d:= (one_div_le_one_div_of_le (by positivity :0<20*M) (by nlinarith only [mu,hp])).trans band.1
  have dp:0<d:=(one_div_pos.mpr hp).trans_le ds
  have du:d≤10^7/H:=by
    apply band.2.trans;rw [div_le_div_iff₀ (by positivity) hp];nlinarith only [ml,hp]
  have de0:d≤1/10^12:=du.trans ((div_le_iff₀ hp).mpr (by nlinarith only [large]))
  have cd:1000≤c*d:=by
    have eq:10^100≤c/H:=(le_div_iff₀ hp).mpr hc
    nlinarith only [eq,mul_le_mul_of_nonneg_left ds cp.le,show c*(1/H)=c/H by ring]
  have delay:100*M≤(j:ℝ):=by nlinarith only [jr,mu,hc,large]
  have adj:(m:ℝ)+1+(1-129/100)*M-(129/100)/6= -(94/100):=by nlinarith only [mt,dt]
  have hot:1000*log B≤B*(d/2):=by
    have v:10^7*log B≤B/H:=(le_div_iff₀ hp).mpr (by nlinarith only [thermal])
    nlinarith only [v,mul_le_mul_of_nonneg_left ds bp.le,show B*(1/H)=B/H by ring,Real.log_nonneg (by linarith only [bb]:1≤B)]
  have jlen:(((11*J+6:ℕ):ℝ))≤B^2:=by dsimp only [J];push_cast;nlinarith only [iq,hB,large,bb,mul_le_mul_of_nonneg_right bb bp.le]
  have lim:(m:ℝ)≤B^2:=by nlinarith only [mt,iq,hB,large,bb,mul_le_mul_of_nonneg_right bb bp.le]
  have frozen:=chilling bp hp ds thermal
  have D4:0<B^4:=by positivity
  have b3:10^100≤B^3:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^200) bb 3]
  have b4:10^100*B≤B^4:=by nlinarith only [mul_le_mul_of_nonneg_right b3 bp.le]
  have sm:1/B^4≤d/200000:=by
    have sm':1/B^4≤(1/H)/200000:=by rw [div_le_div_iff₀ D4 (by norm_num)];rw [one_div_mul_eq_div,le_div_iff₀ hp];nlinarith only [b4,hB,hp]
    linarith only [sm',ds]
  have mass:((26*j:ℕ):ℝ)*(1/B^4)≤1/10000:=by
    push_cast;rw [mul_one_div,div_le_div_iff₀ D4 (by norm_num)];nlinarith only [b4,jq,heat,bp]
  have height:1000*d≤(j:ℝ)/c:=by
    rw [le_div_iff₀ cp];nlinarith only [mul_le_mul_of_nonneg_right de0 cp.le,jr,hc,large]
  have cap:2000*(M+1+100*(j:ℝ))≤c:=by nlinarith only [jq,hc,mu,large]
  refine ⟨⟨J,m,j,d,⟨big,delay,dp,by linarith only [de0],cd,r,adj,by linarith only [bb],hot,⟨jlen,lim⟩,?_,sm,mass,height,cap⟩,ds,du,frozen⟩⟩
  apply (exp_le_exp.mpr ?_).trans frozen;nlinarith only [mul_nonneg bp.le dp.le]
end LogisticUniformCollision.HighBox
