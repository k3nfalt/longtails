import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
namespace LogisticUniformCollision
namespace Param
open Replay
lemma ceiling {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ)
    (f:Frame) (eq:f=frame (V (rounds B)) c e) (j:ℕ) (U:Region (run B f j))
    (guard:danger B f j≤1/1000) : (run B f j).S f B≤B*μ := by
  subst f
  obtain ⟨C,_,_,dl,du,_⟩:=setup large cp ep
  let f:=frame (V (rounds B)) c e;let q:=run B f j
  let x:=atX B f j;let z:=atD B f j
  obtain ⟨xp,zp,X,Z,sx,sz⟩:=edges B f j
  have xg:x∈Set.Icc (0:ℝ) (1/1000):=⟨xp,(le_max_left ..).trans guard⟩
  have zg:z∈Set.Icc (0:ℝ) (1/1000):=⟨zp,(le_max_right ..).trans guard⟩
  have s2:f.s≤1/1000000:=C.scale.2.trans C.delta.2
  have ne:=Real.exp_pos (-B/1000)
  have sm:33*Real.exp (-B/1000)≤1/1000:=by linarith only [C.ghost,C.delta.2,ne]
  have sp:=sweep U C.coef C.bp.le (by linarith only [C.fine]) ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.order
    ⟨C.scale.1,by linarith only [s2]⟩ xg zg X Z sm
  have neg:=half (sz ▸ (by linarith only [zg.2]:atD B f j≤1/2))
  have mom:=half (sx ▸ (by linarith only [xg.2]:atX B f j≤1/2))
  have d:0≤f.d:=by linarith only [dl]
  have pos:=mul_nonneg (mul_nonneg C.bp.le d) xp
  have add:=mul_nonpos_of_nonneg_of_nonpos d mom
  have h:=error large
  have ex:=Real.exp_le_exp.mpr (show -B/1000≤ -(B*m) by dsimp [m,μ];linarith only [large])
  have eh:=mul_le_mul_of_nonneg_left ex C.bp.le
  change B*Real.exp (-(B*m))≤1/10^22 at h
  change q.S f B≤_
  dsimp only [State.S,μ]
  nlinarith only [(abs_le.mp sp.first).1,neg,add,pos,h,eh,large]
lemma last {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c) :
    let J:=rounds B;let f:=frame (V J) c μ
    25*B*μ≤(State.nominal f J).S f B := by
  intro J f
  have ep:|μ|≤μ:=by norm_num [μ]
  obtain ⟨C,_,_,dl,du,cv⟩:=setup large cp ep
  obtain ⟨_,_,n,_,_,_,_,_,_⟩:=counts large
  have np:0<V J:=by linarith only [n]
  have one:r J J=1 :=div_self np.ne'
  obtain ⟨_,u,v,_⟩:=locbounds (j:=J) n cv ep C.bp (by rw [one];norm_num [μ])
  rw [one] at u v
  have dp:0≤f.d := by linarith only [dl]
  have Mh:=Model.high (μ:=μ) (by norm_num [μ]) dp
  have q:=mul_le_mul_of_nonneg_left (abs_le.mp u).1 dp
  have dμ:=mul_le_mul_of_nonneg_right du (by norm_num [μ] : 0≤μ)
  have eq:(State.nominal f J).S f B/B=(State.nominal f J).Z f B/B+f.d*((State.nominal f J).X f B/B) := by unfold State.S;ring
  have bound:25*μ≤(State.nominal f J).S f B/B:=by
    rw [eq];change f.d*μ≤1*μ at dμ
    change f.d * -(μ/1000)≤ f.d*((State.nominal f J).X f B/B-Model.u 1 μ) at q
    have vq: -(μ/20)≤(State.nominal f J).Z f B/B-Model.v 1 μ :=(abs_le.mp v).1
    nlinarith only [Mh,q,vq,dμ,show 0≤μ by norm_num [μ]]
  nlinarith only [(le_div_iff₀ C.bp).mp bound]
end Param
end LogisticUniformCollision
