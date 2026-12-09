import LongTails.Proofs.SeparableLogisticRelay.RelaySplit
import LongTails.Proofs.SeparableLogisticRelay.RelayChoose
namespace LogisticUniformCollision.Warm
open Replay Param LogisticUniformRelay Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma shorter {B:ℝ} (f:ℝ→Frame) (w:ℝ→State) (F:ContinuousFrame f) (V:ContinuousState w) (ok:ℝ→Prop)
    (band:∀x,ok x→Corridor B (f x) (w x)) {D:ℝ}
    (S:spanLength (fun x=>((w x).X (f x) B+8)/16) ok D):
    let u:=fun x=>orbit B (f x) (w x) 3
    spanLength (fun x=>((u x).X (f x) B+8)/16) (fun x=>ok x ∧ |(w x).X (f x) B|≤8 ∧ r B (f x) (w x) 0 1∈Icc (1/8:ℝ) (7/8)) (D/2):=by
  intro u
  obtain ⟨a,b,ab,len,ends,all⟩:=S
  let P:=fun z=>ok z ∧ z∈Icc a b
  have extended:span (fun x=>((w x).X (f x) B+8)/16) P:=⟨a,b,ab,ends,fun z ez=>⟨⟨(all z ez).1,ez⟩,(all z ez).2⟩⟩
  let U:=fun z=> (ok z ∧ |(w z).X (f z) B|≤8 ∧ r B (f z) (w z) 0 1∈Icc (1/8:ℝ) (7/8))
  let hi:=fun z=>r B (f z) (w z) 0 1∈Icc (55/100:ℝ) (86/100)
  let lo:=fun z=>r B (f z) (w z) 0 1∈Icc (14/100:ℝ) (37/100)
  let Y:=fun z=>((u z).X (f z) B+8)/16
  have move (v:Bool):
      span Y (fun z=>(U z ∧ z∈Icc a b) ∧ (if v then hi z else lo z)):=by
    obtain ⟨p,q,pq,e,h⟩:=choose f w F V P (fun z oz=>band z oz.1) extended v
    refine ⟨p,q,pq,e,?_⟩
    intro z ez;obtain ⟨⟨⟨H,R⟩,val⟩,E⟩:=h z ez
    change ok z∧z∈Icc a b at H
    have broad:r B (f z) (w z) 0 1∈Icc (1/8:ℝ) (7/8):=by
      cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] at val <;> constructor <;> linarith only [val.1,val.2]
    exact ⟨⟨⟨⟨H.1,R,broad⟩,H.2⟩,by cases v <;> exact val⟩,E⟩
  have closed:=halve Y U hi lo (a:=a) (b:=b) (fun z h l=>by linarith only [h.1,l.2]) (move true) (move false)
  obtain ⟨p,q,pq,t,e,h⟩:=closed
  exact ⟨p,q,pq,by linarith only [t,len],e,h⟩
end LogisticUniformCollision.Warm
