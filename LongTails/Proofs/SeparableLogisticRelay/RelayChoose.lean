import LongTails.Proofs.SeparableLogisticRelay.RelayBranch
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmBand
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
namespace LogisticUniformCollision.Warm
open Replay Param Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma choose {B:ℝ} (f:ℝ→Frame) (w:ℝ→State) (F:ContinuousFrame f) (V:ContinuousState w) (ok:ℝ→Prop)
    (band:∀x,ok x→Corridor B (f x) (w x)) (S:span (fun x=>((w x).X (f x) B+8)/16) ok)
    (high:Bool):
    let l:ℝ:=if high then 55/100 else 14/100
    let h:ℝ:=if high then 86/100 else 37/100
    let u:=fun x=>orbit B (f x) (w x) 3
    span (fun x=>((u x).X (f x) B+8)/16) (fun x=>(ok x ∧ |(w x).X (f x) B|≤8) ∧ r B (f x) (w x) 0 1∈Icc l h):=by
  intro l h u
  let X:=fun x=>(w x).X (f x) B
  let Y:=fun x=>(u x).X (f x) B
  have cX (v:ℝ→State) (sv:ContinuousState v): Continuous (fun x=>(v x).X (f x) B):=by
    rcases sv with ⟨la,e,h⟩;rcases F with ⟨d,t,k,s⟩;dsimp only [State.X,State.second,Frame.a];fun_prop
  have cx:Continuous X:=cX w V
  have cy:Continuous Y:=cX u (iter f F B w V 3)
  have ra:1/8≤l ∧ h≤7/8 ∧ l<h:=by cases high <;> norm_num [l,h]
  have q (x:ℝ):r B (f x) (w x) 0 1=Real.sigmoid (X x):=rfl
  change span (fun x=>(Y x+8)/16) (fun x=>(ok x ∧ |X x|≤8) ∧ r B (f x) (w x) 0 1∈Icc l h)
  simp only [q]
  apply LogisticUniformRelay.branch cx cy S ra.1 ra.2.1 ra.2.2
  have bounds (x:ℝ) (O:ok x) (R:|X x|≤8) (hi:Real.sigmoid (X x)∈Icc (1/8:ℝ) (7/8)):=
    corridor_edges (band x O) R (by rwa [q])
  have bp (x:ℝ) (O:ok x): 10^8≤B:=(band x O).large
  have n {y:ℝ} (z:y/B≤ -8/100) (big:10^8≤B):y≤ -8:=by nlinarith only [(div_le_iff₀ (by linarith only [big]:0<B)).mp z,big]
  have p {y:ℝ} (z:8/100≤y/B) (big:10^8≤B):8≤y:=by nlinarith only [(le_div_iff₀ (by linarith only [big]:0<B)).mp z,big]
  cases high with
  | true=>
    left;intro x O R;constructor
    · intro z;change Real.sigmoid (X x)=55/100 at z
      exact n ((bounds x O R (by rw [z];norm_num)).2.2.1 ((q x).trans z)) (bp x O)
    · intro z;change Real.sigmoid (X x)=86/100 at z
      exact p ((bounds x O R (by rw [z];norm_num)).2.2.2 ((q x).trans z)) (bp x O)
  | false=>
    right;intro x O R;constructor
    · intro z;change Real.sigmoid (X x)=14/100 at z
      exact p ((bounds x O R (by rw [z];norm_num)).1 ((q x).trans z)) (bp x O)
    · intro z;change Real.sigmoid (X x)=37/100 at z
      exact n ((bounds x O R (by rw [z];norm_num)).2.1 ((q x).trans z)) (bp x O)
end LogisticUniformCollision.Warm
