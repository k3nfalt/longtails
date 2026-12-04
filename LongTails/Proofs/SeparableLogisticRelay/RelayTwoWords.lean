import LongTails.Proofs.SeparableLogisticRelay.RelayPaidWord
import LongTails.Proofs.SeparableLogisticRelay.RelayMarked
namespace LogisticUniformCollision.Warm
open Replay Param Set LongTails.Proofs.SeparableLogisticPlanarShooting LogisticUniformRelay
lemma twowords {B D:ℝ} (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (ok:ℝ→Prop) (up:Bool) (a b:ℝ) (ab:a≤b) (len:b-a≤D)
    (ends:((((w a).X (f a) B+8)/16=0 ∧ ((w b).X (f b) B+8)/16=1) ∨
      (((w a).X (f a) B+8)/16=1 ∧ ((w b).X (f b) B+8)/16=0)))
    (all:∀x∈Icc a b,ok x ∧ ((w x).X (f x) B+8)/16∈Icc (0:ℝ) 1)
    (band:∀j<10,∀v∈Icc a b,Corridor B (f v) (orbit B (f v) (w v) (3*j))):
    let p:=fun j v=>orbit B (f v) (w v) (3*j)
    let X:=fun j v=>(p j v).X (f v) B
    ∃spin:Bool,spanLength (fun v=>(X 10 v+8)/16) (fun v=>ok v ∧ v∈Icc a b ∧ ∀i<10,|X i v|≤8 ∧
      r B (f v) (p i v) 0 1∈Icc (if activation up spin i then 55/100 else 14/100:ℝ) (if activation up spin i then 86/100 else 37/100)) (D/2):=by
  intro p X
  let P:=fun v=>ok v ∧ v∈Icc a b
  have initial:span (fun v=>((w v).X (f v) B+8)/16) P:=
    ⟨a,b,ab,ends,fun v hv=>⟨⟨(all v hv).1,hv⟩,(all v hv).2⟩⟩
  let H:=fun (s:Bool) v=>∀i<10,|X i v|≤8 ∧ r B (f v) (p i v) 0 1∈Icc
    (if activation up s i then 55/100 else 14/100:ℝ) (if activation up s i then 86/100 else 37/100)
  have spans (s:Bool):span (fun v=>(X 10 v+8)/16) (fun v=>(P v ∧ v∈Icc a b) ∧ H s v):=by
    obtain ⟨p0,q,pq,e,h⟩:=word f w CF CW P initial 10 (activation up s) (fun j hj v z=>band j hj v z.2)
    refine ⟨p0,q,pq,e,?_⟩
    intro v hv;obtain ⟨⟨pv,hist⟩,o⟩:=h v hv;exact ⟨⟨⟨pv,pv.2⟩,hist⟩,o⟩
  have dis (v:ℝ) (x:H true v) (y:H false v):False:=by
    have A:=(x 0 (by decide)).2.1;have C:=(y 0 (by decide)).2.2
    norm_num [activation] at A C;linarith only [A,C]
  obtain ⟨spin,p0,q,pq,l,e,h⟩:=halve_mark _ P _ _ dis (spans true) (spans false)
  refine ⟨spin,p0,q,pq,by linarith only [len,l],e,?_⟩
  intro v hv;obtain ⟨⟨q1,y⟩,o⟩:=h v hv
  exact ⟨⟨q1.1,q1.2,by cases spin <;> exact y⟩,o⟩
end LogisticUniformCollision.Warm
