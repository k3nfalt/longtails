import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
import LongTails.Proofs.SeparableLogisticMixedData
namespace LogisticUniformCollision
namespace Param
open LongTails.Proofs
open LongTails.Setups.SeparableLogisticLossGD
def lift (f:Frame):SeparableLogisticMixedEpoch.Frame:=⟨f.a,f.b,f.k,f.s⟩
def point (f:Frame) (w:State):SeparableLogisticMixedEpoch.State:=⟨w.first,(1+f.a)*w.E,w.h⟩
lemma read (f:Frame) (w:State): (lift f).score₂ (point f w)=w.second f ∧ (lift f).score₃ (point f w)=w.third f :=by
  dsimp only [lift,point,SeparableLogisticMixedEpoch.Frame.score₂,SeparableLogisticMixedEpoch.Frame.score₃,State.first,State.second,State.third,Frame.a,Frame.b,Frame.K]
  constructor <;> ring
lemma conjugate (f:Frame) (w:State) (u v z:ℝ):
    point f (w.add f u v z)=(lift f).advance (point f w) u v z :=by
  apply SeparableLogisticMixedEpoch.State.extensionality <;> dsimp only [lift,point,SeparableLogisticMixedEpoch.Frame.advance,SeparableLogisticMixedEpoch.Frame.m,State.add,State.first,Frame.a,Frame.b] <;> ring
lemma exact {p:Params} (hn:(p.n:ℕ)=3) {B c g e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ)
    (R:0<p.R) (gp:0<g) (G:p.R*g=p.γ) (cg:c*g^2=1) :
    let f:=frame (V (rounds B)) c e
    let D:=SeparableLogisticMixedData.observations hn (lift f)
    margin D=p.γ ∧ radius D=p.R :=by
  intro f D
  obtain ⟨C,_,_,_,_,cv⟩:=setup large cp ep
  obtain ⟨_,_,n,_,_,_,_,_,_⟩:=counts large
  obtain ⟨δp,_,_,_,_,sp,_,_,_,_⟩:=main n cv ep
  change 0<f.δ at δp;change 0<f.s at sp
  have aa:f.a∈Set.Ico (0:ℝ) 1:=⟨by linarith only [C.coef.aa.1],by dsimp only [Frame.a];linarith only [δp]⟩
  have mm:0≤1-f.a^2:=by nlinarith only [mul_nonneg (show 0≤1-f.a by linarith only [aa.2]) (show 0≤1+f.a by linarith only [aa.1])]
  have sm:1-f.a^2≤2*f.δ:=by dsimp only [Frame.a];nlinarith only [sq_nonneg f.δ]
  have z:(lift f).z≤1:=by
    change f.b^2+f.k^2*(1-f.a^2)+f.s≤1
    rw [C.order]
    have ub:=mul_self_le_mul_self (by linarith only [C.coef.bb.1]:0≤f.b) C.coef.bb.2
    nlinarith only [ub,sm,C.scale.2,C.delta.2]
  have aeq:1-f.a=f.δ:=by unfold Frame.a;ring
  have num:1+f.b+f.k*(1+f.a)=1+f.θ+8:=by dsimp only [Frame.a,Frame.b];rw [C.order];ring
  have pos:0<1+f.θ+8:=by linarith only [C.phase.1]
  have rat:f.s=(1+f.θ+8)^2/(c-2/f.δ):=rfl
  have den:c-2/f.δ≠0:=by intro bad;rw [bad,div_zero] at rat;linarith only [rat,sp]
  have dist:2/(1-f.a)+(1+f.b+f.k*(1+f.a))^2/f.s=c:=by rw [aeq,num,rat];field_simp [δp.ne',pos.ne',den];ring
  exact SeparableLogisticMixedData.exact_data hn (lift f) aa (by change 0≤f.b;linarith only [C.coef.bb.1]) (by change 0≤f.k;rw [C.order];norm_num) mm sp z gp R G (dist ▸ cg)
end Param
end LogisticUniformCollision
