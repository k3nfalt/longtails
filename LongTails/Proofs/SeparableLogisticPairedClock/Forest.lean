import LongTails.Proofs.SeparableLogisticPairedClock.FullTree
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFirings
namespace LongTails.Proofs.SeparableLogisticPairedClock
variable {α ι:Type} [DecidableEq ι]
def twig (tag:α×Bool→ι)(i:α):TournamentFirings.Tree ι:=
  .join 0 (.leaf (tag (i,false))) (.leaf (tag (i,true)))
def forest (tag:α×Bool→ι)(K:ℕ)(i:α):List α→TournamentFirings.Tree ι
  | []=>twig tag i
  | j::js=>.join K (twig tag i) (forest tag K j js)
lemma labels (tag:α×Bool→ι)(K:ℕ)(i:α)(l:List α)(x:ι):
    x∈(forest tag K i l).labels ↔ ∃j∈i::l,∃b:Bool,x=tag (j,b):=by
  induction l generalizing i with
  | nil=>
    simp only [forest,twig,Tree.labels,Finset.mem_union,Finset.mem_singleton,List.mem_singleton,exists_eq_left]
    constructor
    · rintro (h|h);exact ⟨false,h⟩;exact ⟨true,h⟩
    · rintro ⟨b,h⟩;cases b;exact Or.inl h;exact Or.inr h
  | cons j l ih=>
    rw [forest,Tree.labels,Finset.mem_union,ih]
    constructor
    · rintro (h|⟨k,mem,b,eq⟩)
      · change x∈({tag (i,false)}∪{tag (i,true)}:Finset ι) at h
        rcases Finset.mem_union.mp h with h|h
        · exact ⟨i,List.mem_cons_self,false,Finset.mem_singleton.mp h⟩
        · exact ⟨i,List.mem_cons_self,true,Finset.mem_singleton.mp h⟩
      · exact ⟨k,List.mem_cons_of_mem _ mem,b,eq⟩
    · rintro ⟨k,mem,b,eq⟩
      rcases List.mem_cons.mp mem with same|rest
      · subst k;left;cases b <;> simp [twig,Tree.labels,eq]
      · exact Or.inr ⟨k,rest,b,eq⟩

omit [DecidableEq ι] in
lemma costProduct (tag:α×Bool→ι)(K:ℕ)(i:α)(l:List α):
    (forest tag K i l).costs.length=2*l.length+1 ∧
      ((forest tag K i l).costs.map (·+1)).prod=(K+1)^l.length:=by
  induction l generalizing i with
  | nil=>simp [forest,twig,Tree.costs]
  | cons j l ih=>
    obtain ⟨len,prod⟩:=ih j
    simp only [forest,twig,Tree.costs,List.nil_append,List.cons_append,List.length_cons,List.length_append,
      List.length_nil,List.map_cons,List.map_append,List.map_nil,List.prod_cons,List.prod_nil,List.prod_append] at *
    constructor
    · omega
    · rw [prod,pow_succ];ring
variable [Fintype ι] {G:ι→ι→ℝ}{q f s:ℝ}
lemma forestLaw (net:Network G f s)(tag:α×Bool→ι)(inj:Function.Injective tag)
    (edge:∀i,G (tag (i,false)) (tag (i,true))≤ -q)(K:ℕ)(weak:q^(K+1)≤f)(i:α)(l:List α)(unique:(i::l).Nodup):
    (forest tag K i l).lawful G q:=by
  have fork(j): (twig tag j).lawful G q:=by
    refine ⟨trivial,trivial,?_,?_⟩
    · change Disjoint {tag (j,false)} {tag (j,true)}
      rw [Finset.disjoint_singleton_left,Finset.mem_singleton]
      intro same;have impossible:=congrArg Prod.snd (inj same);contradiction
    · intro x hx y hy
      have xx:x=tag (j,false):=Finset.mem_singleton.mp hx
      have yy:y=tag (j,true):=Finset.mem_singleton.mp hy
      rw [xx,yy];simpa using edge j
  induction l generalizing i with
  | nil=>exact fork i
  | cons j l ih=>
    have fresh: i∉j::l:= (List.nodup_cons.mp unique).1
    have sep:Disjoint (twig tag i).labels (forest tag K j l).labels:=by
      apply Finset.disjoint_left.mpr
      intro v one more
      obtain ⟨k,km,b,eq⟩:=(labels tag K i [] v).mp one
      obtain ⟨k',km',b',eq'⟩:=(labels tag K j l v).mp more
      have same:k=k':=congrArg Prod.fst (inj (eq.symm.trans eq'))
      exact fresh ((List.mem_singleton.mp km) ▸ (same ▸ km'))
    refine ⟨fork _,ih j (List.nodup_cons.mp unique).2,sep,?_⟩
    intro x hx y hy
    have ne:y≠x:=fun eq=> Finset.disjoint_left.mp sep hx (eq ▸ hy)
    exact (net.floor _ _ ne).trans (neg_le_neg weak)
lemma forestClock (net:Network G f s)(tag:α×Bool→ι)(inj:Function.Injective tag)
    (edge:∀i,G (tag (i,false)) (tag (i,true))≤ -q)(K:ℕ)(weak:q^(K+1)≤f)
    (i:α)(l:List α)(unique:(i::l).Nodup)(q0:0≤q)(q1:q≤1)(f1:f≤1)(clock:ℕ):
    ∃head:ι,∀v:ι→ℝ,(∀j,0≤v j)→∃u:List ι,
       (clock+(2*l.length+1)).choose (2*l.length+1)≤(K+1)^l.length*u.length ∧
       pivots G (q^clock*f^(2*l.length+1)*v head) u v:=by
  let tree:=forest tag K i l
  let x:Book G q:=⟨tree,forestLaw net tag inj edge K weak i l unique,false⟩
  refine ⟨x.tip net.symmetric,?_⟩
  intro v nonneg
  obtain ⟨u,len,_,marks⟩:=completeTree net q0 q1 f1 x clock v nonneg
  obtain ⟨size,product⟩:=costProduct tag K i l
  have bound:=(weightedCount clock tree.costs).trans (Nat.mul_le_mul_left _ len)
  change _≤(tree.costs.map (·+1)).prod*u.length at bound
  dsimp only [tree] at bound
  rw [product,rows,size] at bound
  exact ⟨u,bound,by simpa only [x,tree,size] using marks⟩
end LongTails.Proofs.SeparableLogisticPairedClock
