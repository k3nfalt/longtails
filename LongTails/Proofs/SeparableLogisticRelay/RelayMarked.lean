import LongTails.Proofs.SeparableLogisticRelay.RelaySplit
import LongTails.Proofs.SeparableLogisticRelay.RelayChoose
namespace LogisticUniformRelay
open Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma halve_mark (f:ℝ→ℝ) (ok H L:ℝ→Prop) {a b:ℝ} (no:∀z,H z→L z→False)
    (h:span f (fun z=>(ok z ∧ z∈Icc a b) ∧ H z)) (l:span f (fun z=>(ok z ∧ z∈Icc a b) ∧ L z)):
    ∃v:Bool,spanLength f (fun z=>ok z ∧ (if v then H z else L z)) ((b-a)/2) :=by
  obtain ⟨p,q,pq,pe,pv⟩:=h;obtain ⟨r,s,rs,re,rv⟩:=l
  have left: p∈Icc a b:=(pv p (left_mem_Icc.mpr pq)).1.1.2
  have qr: q∈Icc a b:=(pv q (right_mem_Icc.mpr pq)).1.1.2
  have rl: r∈Icc a b:=(rv r (left_mem_Icc.mpr rs)).1.1.2
  have sr: s∈Icc a b:=(rv s (right_mem_Icc.mpr rs)).1.1.2
  have dis:q≤r ∨ s≤p:=by
    by_contra! g
    let z:=max p r
    have one:z∈Icc p q:=⟨le_max_left ..,max_le pq g.1.le⟩
    have two:z∈Icc r s:=⟨le_max_right ..,max_le g.2.le rs⟩
    exact no z (pv z one).1.2 (rv z two).1.2
  by_cases d:q-p≤(b-a)/2
  · exact ⟨true,p,q,pq,d,pe,fun z g=>⟨⟨(pv z g).1.1.1,(pv z g).1.2⟩,(pv z g).2⟩⟩
  · refine ⟨false,r,s,rs,?_,re,fun z g=>⟨⟨(rv z g).1.1.1,(rv z g).1.2⟩,(rv z g).2⟩⟩
    rcases dis with e|e <;> linarith only [e,lt_of_not_ge d,left.1,qr.2,rl.1,sr.2]
end LogisticUniformRelay
namespace LogisticUniformCollision.Warm
open Replay Param LogisticUniformRelay Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma shorter_mark {B:ℝ} (f:ℝ→Frame) (w:ℝ→State) (F:ContinuousFrame f) (V:ContinuousState w) (ok:ℝ→Prop)
    (band:∀x,ok x→Corridor B (f x) (w x)) {D:ℝ}
    (S:spanLength (fun x=>((w x).X (f x) B+8)/16) ok D):
    let u:=fun x=>orbit B (f x) (w x) 3
    ∃v:Bool,spanLength (fun x=>((u x).X (f x) B+8)/16) (fun x=>ok x ∧ |(w x).X (f x) B|≤8 ∧ r B (f x) (w x) 0 1∈Icc (if v then 55/100 else 14/100:ℝ) (if v then 86/100 else 37/100)) (D/2):=by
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
  obtain ⟨v,p,q,pq,t,e,h⟩:=halve_mark Y U hi lo (a:=a) (b:=b) (fun z h l=>by linarith only [h.1,l.2]) (move true) (move false)
  refine ⟨v,p,q,pq,by linarith only [t,len],e,?_⟩
  intro z good
  obtain ⟨⟨A,B⟩,C⟩:=h z good
  exact ⟨⟨A.1,A.2.1,by cases v <;> exact B⟩,C⟩
end LogisticUniformCollision.Warm
