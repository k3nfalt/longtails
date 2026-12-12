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
  scale:d≤10^49/H
  temperature:exp (-(B*(d/200000)))≤1/B^4
lemma calendar {B c H:ℝ} (large:(10:ℝ)^100≤H) (lo:H≤c) (heat:c*log H≤10^36*B):Nonempty (Calibrated B c H):=by
  obtain ⟨hp,bb,cB,hB,thermal⟩:=power_room large lo heat
  have bp:0<B:=by linarith only [bb]
  have cp:0<c:=hp.trans_le lo
  let i:=⌊H/10^50⌋₊;let J:=25*i;let m:=29*i-1;let j:=⌊c/10^8⌋₊;let M:=total J
  have iq:(i:ℝ)≤H/10^50:=Nat.floor_le (by positivity)
  have ir:H/10^50<(i:ℝ)+1:=Nat.lt_floor_add_one _
  have jq:(j:ℝ)≤c/10^8:=Nat.floor_le (by positivity)
  have jr:c/10^8<(j:ℝ)+1:=Nat.lt_floor_add_one _
  have ip:0 < i :=by
    by_contra! bad
    have z:i=0:=by omega
    rw [z] at ir;norm_num at ir;linarith only [large,ir]
  have mt:(m:ℝ)=29*(i:ℝ)-1:=by dsimp only [m];rw [Nat.cast_sub (by omega)];push_cast;ring
  have dt:M=100*(i:ℝ)+5/2:=by dsimp only [M,total,J];push_cast;ring
  have big:1000≤M:=by nlinarith only [dt,ir,large]
  have ml:H/10^49≤M:=by nlinarith only [dt,ir,large]
  have mu:M≤H/10^47:=by nlinarith only [dt,iq,large]
  have mp:0<M:=by linarith only [big]
  obtain ⟨d,band,r⟩:=angle_root (c:=c) big (by linarith only [mu,lo,hp])
  have deep:1/(H/10^45)≤d:=(one_div_le_one_div_of_le (by positivity :0<20*M) (by linarith only [mu,hp])).trans band.1
  have ds:1/H≤d:=(one_div_le_one_div_of_le (by positivity) (by linarith only [hp])).trans deep
  have dp:0<d:=(one_div_pos.mpr hp).trans_le ds
  have du:d≤10^49/H:=by
    apply band.2.trans;rw [div_le_div_iff₀ (by positivity) hp];nlinarith only [ml,hp]
  have de0:d≤1/10^12:=du.trans ((div_le_iff₀ hp).mpr (by nlinarith only [large]))
  have cd:1000≤c*d:=by
    have eq:1000≤c*(1/(H/10^45)):=by
      rw [mul_one_div,le_div_iff₀ (by positivity)];linarith only [lo,hp]
    exact eq.trans (mul_le_mul_of_nonneg_left deep cp.le)
  have delay:100*M≤(j:ℝ):=by linarith only [jr,mu,lo,large]
  have adj:(m:ℝ)+1+(1-129/100)*M-(129/100)/6= -(94/100):=by nlinarith only [mt,dt]
  have hot:1000*log B≤B*(d/2):=by
    have v:2000*log B≤B*(1/(H/10^45)):=by
      rw [mul_one_div,le_div_iff₀ (by positivity)];linarith only [thermal,bp]
    linarith only [v,mul_le_mul_of_nonneg_left deep bp.le]
  have jlen:(((11*J+6:ℕ):ℝ))≤B^2:=by dsimp only [J];push_cast;nlinarith only [iq,hB,large,bb,mul_le_mul_of_nonneg_right bb bp.le]
  have lim:(m:ℝ)≤B^2:=by nlinarith only [mt,iq,hB,large,bb,mul_le_mul_of_nonneg_right bb bp.le]
  have frozen:=chilling bp (by positivity : 0<H/10^45) deep (by linarith only [thermal,bp])
  have D4:0<B^4:=by positivity
  have b3:10^100≤B^3:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^60) bb 3]
  have b4:10^100*B≤B^4:=by nlinarith only [mul_le_mul_of_nonneg_right b3 bp.le]
  have sm:1/B^4≤d/200000:=by
    have sm':1/B^4≤(1/H)/200000:=by rw [div_le_div_iff₀ D4 (by norm_num)];rw [one_div_mul_eq_div,le_div_iff₀ hp];nlinarith only [b4,hB,hp]
    linarith only [sm',ds]
  have mass:((26*j:ℕ):ℝ)*(1/B^4)≤1/10000:=by
    push_cast;rw [mul_one_div,div_le_div_iff₀ D4 (by norm_num)];linarith only [b4,jq,cB,bp]
  have height:1000*d≤(j:ℝ)/c:=by
    rw [le_div_iff₀ cp];linarith only [mul_le_mul_of_nonneg_right de0 cp.le,jr,lo,large]
  have cap:2000*(M+1+100*(j:ℝ))≤c:=by linarith only [jq,lo,mu,large]
  refine ⟨⟨J,m,j,d,⟨big,delay,dp,by linarith only [de0],cd,r,adj,by linarith only [bb],hot,⟨jlen,lim⟩,?_,sm,mass,height,cap⟩,ds,du,frozen⟩⟩
  apply (exp_le_exp.mpr ?_).trans frozen;nlinarith only [mul_nonneg bp.le dp.le]
end LogisticUniformCollision.HighBox
