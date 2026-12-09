import LongTails.Proofs.SeparableLogisticRelay.ShortSeedGeometry

namespace LogisticUniformCollision.ShortSeed

open Param Real Set LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD

lemma dataset {p:Params} (hn:(p.n:ℕ)=3) {N c δ B x g:ℝ} (large:10^8≤N) (dp:0<δ) (thin:1000*N*δ≤1)
    (bp:2048*N≤B) (site:|x|≤16) (bound:10^8≤c*δ)
    (R:0<p.R) (gp:0<g) (G:p.R*g=p.γ) (cg:c*g^2=1) :
    let f:=frame N c δ B x
    let D:=SeparableLogisticMixedData.observations hn (lift f)
    margin D=p.γ ∧ radius D=p.R :=by
  intro f D
  obtain ⟨geo,C,th,sp,_⟩:=geometry large dp thin bp site bound
  change LowGeometry f at geo;change Coeff f at C;change 0<f.s at sp
  have aa:f.a∈Ico (0:ℝ) 1:=⟨by linarith only [C.aa.1],by change 1-δ<1;linarith only [dp]⟩
  have m:0≤1-f.a^2:=by nlinarith only [mul_self_le_mul_self aa.1 aa.2.le]
  have eq:1-f.a=δ:=by dsimp only [Frame.a,f,frame];ring
  have num:1+f.b+f.k*(1+f.a)=1+f.θ+8:=by dsimp only [Frame.b,Frame.a];rw [geo.pitch];ring
  have po:0<1+f.θ+8:=by have z : (74/100:ℝ)≤f.θ:=th.1;linarith only [z]
  have frac:f.s=(1+f.θ+8)^2/(c-2/δ):=rfl
  have den:c-2/δ≠0:=by intro h;rw [h,div_zero] at frac;linarith only [frac,sp]
  have dist:2/(1-f.a)+(1+f.b+f.k*(1+f.a))^2/f.s=c:=by rw [eq,num,frac];field_simp [dp.ne',po.ne',den];ring
  exact SeparableLogisticMixedData.exact_data hn (lift f) aa (by change 0≤f.b;linarith only [C.bb.1])
    (by change 0≤f.k;rw [geo.pitch];norm_num) m sp geo.norm.2 gp R G (dist ▸ cg)

end LogisticUniformCollision.ShortSeed
