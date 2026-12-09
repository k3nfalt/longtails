import LongTails.Proofs.SeparableLogisticRelay.RelayBranch
namespace LogisticUniformRelay
open Set LongTails.Proofs.SeparableLogisticPlanarShooting
def spanLength (f:ℝ→ℝ) (ok:ℝ→Prop) (D:ℝ):Prop:=
  ∃a b:ℝ,a≤b ∧ b-a≤D ∧ ((f a=0 ∧ f b=1) ∨ (f a=1 ∧ f b=0)) ∧ ∀z∈Icc a b,ok z ∧ f z∈Icc 0 1
lemma halve (f:ℝ→ℝ) (ok H L:ℝ→Prop) {a b:ℝ} (no:∀z,H z→L z→False)
    (h:span f (fun z=>(ok z ∧ z∈Icc a b) ∧ H z)) (l:span f (fun z=>(ok z ∧ z∈Icc a b) ∧ L z)):
    spanLength f ok ((b-a)/2) :=by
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
  · exact ⟨p,q,pq,d,pe,fun z g=>⟨(pv z g).1.1.1,(pv z g).2⟩⟩
  · refine ⟨r,s,rs,?_,re,fun z g=>⟨(rv z g).1.1.1,(rv z g).2⟩⟩
    rcases dis with e|e <;> linarith only [e,lt_of_not_ge d,left.1,qr.2,rl.1,sr.2]
end LogisticUniformRelay
