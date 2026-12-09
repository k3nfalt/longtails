import LongTails.Proofs.SeparableLogisticRelay.CollisionFixed
import LongTails.Proofs.SeparableLogisticRelay.CollisionTime
namespace LogisticUniformCollision
namespace Param
open Replay Set LongTails.Proofs.SeparableLogisticPlanarShooting LongTails.Proofs
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
lemma terminal {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c):
    let J:=rounds B
    let f:=fun x:ℝ=>frame (V J) c (clip x)
    span (fun x=>((run B (f x) (J+1)).X (f x) B+8)/16)
      (fun x=>x∈Icc (-μ) μ ∧ ∀ j≤J,danger B (f x) j≤1/1000) :=by
  intro J f
  obtain ⟨_,upper,n,_,_,_,_,_,_⟩:=counts large
  have cx:10^24*V J≤c:=by linarith only [upper,cp,large]
  have F:ContinuousFrame f:=cf n cx
  let P:=fun (j:ℕ) (x:ℝ)=>((run B (f x) j).X (f x) B+8)/16
  have contP:Continuous (P (J+1)) := ((allContinuous f F B (J+1)).2.add continuous_const).div_const _
  have ab:-μ≤μ:=by norm_num [μ]
  apply fixed_span (fun j x=>danger B (f x) j) P J ab (fun j=>(allContinuous f F B j).1) contP
  · simp only [P,f,clipped (left_mem_Icc.mpr ab)]
    exact ⟨fun j jn=>(late large cp jn).1,by linarith only [(late large cp (t:=J) le_rfl).2]⟩
  · obtain ⟨j,le,val⟩:=hardEnd large cp
    exact ⟨j,le,by simpa only [f,clipped (right_mem_Icc.mpr ab)] using val⟩
  · intro t ht x hx prior eq
    have ep:|x|≤μ:=abs_le.mpr hx
    simp only [P,f,clipped hx] at *
    have push:=firstPush large cp ep ht prior eq
    let u:=frame (V J) c x
    have pp:0≤(run B u (t+1)).X u B:=by linarith only [push,large]
    have sig:=Real.sigmoid_monotone pp
    rw [Real.sigmoid_zero,(edges B u (t+1)).2.2.2.2.1] at sig
    refine ⟨lt_of_lt_of_le (by norm_num : (1/1000:ℝ)<(2:ℝ)⁻¹) (sig.trans (le_max_left (atX B u (t+1)) (atD B u (t+1)))),?_⟩
    linarith only [push,large]
lemma actual {p:Params} (hn:(p.n:ℕ)=3) {B c g h:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (R:0<p.R)
    (gp:0<g) (G:p.R*g=p.γ) (cg:c*g^2=1) (step:3*B=h*p.R^2) (small:p.ε<1/6):
    let J:=rounds B
    let f:=fun x:ℝ=>frame (V J) c (clip x)
    let D:=fun x:ℝ=>SeparableLogisticMixedData.observations hn (lift (f x))
    span (fun x=>((run B (f x) (J+1)).X (f x) B+8)/16)
      (fun x=>x∈Icc (-μ) μ ∧ LongTails.Setups.SeparableLogisticLossGD.margin (D x)=p.γ ∧ radius (D x)=p.R ∧
        ∀ t≤1+time (J+1),p.ε<loss (D x) ((stoppedStep (D x) h)^[t] 0)) :=by
  intro J f D
  obtain ⟨l,r,ord,ends,past⟩:=terminal large cp
  refine ⟨l,r,ord,ends,?_⟩
  intro x hx;obtain ⟨⟨inside,safe⟩,range⟩:=past x hx
  obtain ⟨γ,R0⟩:=exact hn large cp (clamp x) R gp G cg
  have C:Control B η (f x):=(setup large cp (clamp x)).1
  have a:0≤(f x).a:=by linarith only [C.coef.aa.1]
  have mm:0≤(lift (f x)).m:=by
    change 0≤1-(f x).a^2
    nlinarith only [mul_nonneg (show 0≤1-(f x).a by linarith only [C.coef.aa.2]) (show 0≤1+(f x).a by linarith only [a])]
  exact ⟨⟨inside,γ,R0,Physical.misses hn (f x) B h C.bp.le R step mm C.scale.1 _ small
    (physicalLive large cp (clamp x) safe)⟩,range⟩
end Param
end LogisticUniformCollision
