import LongTails.Proofs.SeparableLogisticRelay.RelayLaunch
namespace LogisticUniformCollision.Balanced
open Replay Set
lemma launch_pivot {B r A:ℝ} {f:Frame} {w:State} (geo:99/100≤f.a) (site:10^6≤U f w B)
    (hi:U f w B≤A) (r0:2*(1+Real.log A)≤r):
    (u f w B= -r→weights B f w 1≤18/100) ∧
    (u f w B=r→32/100≤weights B f w 1) ∧
    (18/100≤weights B f w 1→weights B f w 0≤Reset.ε₀):=by
  let V:=U f w B;let x:=u f w B
  obtain ⟨one,two⟩:=pair f w B
  change weights B f w 0=R V x at one
  change weights B f w 1=R V (-f.a*x) at two
  have vp:0<V:=Real.exp_pos _
  have ap:0<A:=vp.trans_le hi
  have lp:0≤Real.log A:=Real.log_nonneg (by linarith only [hi,site])
  have odd {u:ℝ} (pos:0≤u):R V u≤1/10^6:=by
    have g:=Real.one_le_exp_iff.mpr pos
    dsimp only [R];rw [one_div_le_one_div (by positivity) (by norm_num:(0:ℝ)<10^6)]
    nlinarith only [mul_le_mul_of_nonneg_left g vp.le,site]
  have qsmall:u f w B≤0→weights B f w 1≤1/10^6:=by
    intro p;rw [two];exact odd (mul_nonneg_of_nonpos_of_nonpos (by linarith only [geo]) p)
  constructor
  · intro h;apply (qsmall (by linarith only [h,r0,lp])).trans;norm_num
  constructor
  · intro h;rw [two,show x=r from h]
    have m:Real.log A≤f.a*r:=by nlinarith only [mul_le_mul_of_nonneg_right geo (show 0≤r by linarith only [r0,lp]),lp,r0]
    have ee:=Real.exp_le_exp.mpr m
    rw [Real.exp_log ap] at ee
    have gain:V*Real.exp (-f.a*r)≤1:=by rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)];exact hi.trans ee
    dsimp only [R];rw [le_div_iff₀ (by positivity :0<1+V*Real.exp (-f.a*r))]
    linarith only [gain]
  · intro h
    have p:0≤x:=by by_contra! n;linarith only [qsmall n.le,h]
    rw [one];exact (odd p).trans (by norm_num [Reset.ε₀])
end LogisticUniformCollision.Balanced
