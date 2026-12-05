import LongTails.Proofs.SeparableLogisticRelay.CollisionParameters

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real

noncomputable def periods (B:ℝ):ℕ:=⌈10^8*(1+log B)⌉₊

lemma resources {B δ:ℝ} (big:10^80≤B) (lg:1≤log B) (_dp:0<δ) (beta:1≤B*δ) (band:B*δ≤log B) :
    let J:=periods B
    let N:=V J
    let e:=3*(time J:ℝ)*exp (-(B*(1/(100*N))))
    10^8≤N ∧ N*δ≤1/10^8 ∧ 2048*N≤B ∧ 100*log B≤B*(N*δ) ∧
    11*e≤1/(100*N) ∧ B*e≤1/8 :=by
  intro J N e
  have bp:0<B:=by linarith only [big]
  have g:0≤10^8*(1+log B):=by linarith only [lg]
  have lower:10^8*(1+log B)≤(J:ℝ):=Nat.le_ceil _
  have upper:(J:ℝ)<10^8*(1+log B)+1:=Nat.ceil_lt_add_one g
  have form:N=1.5+4*(J:ℝ):=rfl
  have nb:10^8≤N:=by linarith only [form,lower,lg]
  have np:0<N:=by linarith only [nb]
  have top:N≤10^9*log B:=by linarith only [form,upper,lg]
  have size:0≤log B/2:=by linarith only [lg]
  have sq:=pow_div_factorial_le_exp (log B/2) size 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one] at sq
  let t:=exp (log B/2)
  have t0:0<t:=exp_pos _
  have tt:t*t=B:=by dsimp only [t];rw [←exp_add,show log B/2+log B/2=log B by ring,exp_log bp]
  have tl:10^40≤t:=by by_contra! no;nlinarith only [mul_self_lt_mul_self t0.le no,tt,big]
  have pk:(log B)^2≤8*t:=by change _≤t at sq;linarith only [sq]
  have major:10^17*(log B)^2≤B:=by nlinarith only [pk,tt,mul_le_mul_of_nonneg_right tl t0.le]
  have key:10^8*N*log B≤B:=by nlinarith only [mul_le_mul_of_nonneg_right top (show 0≤log B by linarith only [lg]),major]
  have wide:2048*N≤B:=by nlinarith only [key,mul_le_mul_of_nonneg_left lg np.le,np]
  have small:N*δ≤1/10^8:=by
    apply (mul_le_mul_iff_left₀ bp).mp
    nlinarith only [mul_le_mul_of_nonneg_left band np.le,key]
  have thick:100*log B≤B*(N*δ):=by nlinarith only [mul_le_mul_of_nonneg_left beta np.le,form,lower,lg]
  have cal:2*log B≤B*(1/(100*N)):=by
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    nlinarith only [key,mul_nonneg np.le (show 0≤log B by linarith only [lg])]
  have cap:exp (-(B*(1/(100*N))))≤1/(B*B):=by
    apply (exp_le_exp.mpr (neg_le_neg cal)).trans_eq
    rw [exp_neg,show 2*log B=log B+log B by ring,exp_add,exp_log bp,one_div]
  have time':(time J:ℝ)≤4*N:=by
    dsimp only [time];push_cast;linarith only [form,Nat.cast_nonneg J (α:=ℝ)]
  have ee : e*(B*B)≤12*N:=by
    have q:exp (-(B*(1/(100*N))))*(B*B)≤1:=(le_div_iff₀ (mul_pos bp bp)).mp cap
    dsimp only [e];nlinarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (time J) (α:=ℝ)),time']
  have bound:B*e≤1/8:=by apply (mul_le_mul_iff_left₀ bp).mp;nlinarith only [ee,wide,np]
  refine ⟨nb,small,wide,thick,?_,bound⟩
  rw [le_div_iff₀ (by positivity)]
  have ep : 0≤e:=by dsimp only [e];positivity
  nlinarith only [bound,mul_le_mul_of_nonneg_right wide ep]

end LogisticUniformCollision.ShortSeed
