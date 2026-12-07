import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ScoreSchedule

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Proofs.SeparableLogisticObtuse

namespace TournamentFirings

def volume (t:ℕ) (ws:List ℕ) : ℕ :=
  match ws with
  | []=>1
  | j::xs=>volume t xs + if j+1≤t then volume (t-(j+1)) (j::xs) else 0
termination_by t+ws.length
decreasing_by all_goals simp only [List.length_cons];omega

structure Scheme {ι:Type*} [DecidableEq ι] (G:ι→ι→ℝ) (q f:ℝ) where
  X:Type
  head:X→ι
  carrier:X→Finset ι
  costs:X→List ℕ
  contains:∀x,head x∈carrier x
  move:∀x j ws,costs x=j::ws→∃l r,costs l=ws ∧ costs r=j::ws ∧
    carrier l⊆carrier x ∧ carrier r⊆carrier x ∧ head r∉carrier l ∧
    G (head x) (head l)≤ -f ∧ G (head x) (head r)≤ -(q^(j+1))

variable {ι:Type*} [Fintype ι] [DecidableEq ι] {G:ι→ι→ℝ} {q f σ:ℝ}

lemma realization {f₀:ℝ} (P:Scheme G q f) (Gfit:Network G f₀ σ) (q0:0≤q) (q1:q≤1) (f0:0≤f) (f1:f≤1)
    (x:P.X) (t:ℕ) (v:ι→ℝ) (vn:∀i,0≤v i) :
    ∃l:List ι, volume t (P.costs x)≤l.length ∧ (∀i∈l,i∈P.carrier x) ∧
      pivots G (q^t*f^(P.costs x).length*v (P.head x)) l v := by
  generalize e:t+(P.costs x).length=N
  induction N using Nat.strong_induction_on generalizing x t v with
  | h N ih =>
    have val: q^t*f^(P.costs x).length*v (P.head x)≤v (P.head x):=by
      have l:=mul_le_mul (pow_le_one₀ q0 q1 (n:=t)) (pow_le_one₀ f0 f1 (n:=(P.costs x).length)) (pow_nonneg f0 _) zero_le_one
      simpa using mul_le_mul_of_nonneg_right l (vn _)
    cases hw:P.costs x with
    | nil => exact ⟨[P.head x],by simp [volume],by simpa using P.contains x,by simpa [hw,pivots] using val⟩
    | cons j ws =>
      rw [hw,List.length_cons] at e
      obtain ⟨l,r,lc,rc,lsub,rsub,exc,weak,strong⟩:=P.move x j ws hw
      let w:=next G (P.head x) v
      have wn:=nextPos Gfit (P.head x) vn
      have lon:t+(P.costs l).length<N:=by rw [lc];omega
      obtain ⟨u,ul,um,ok⟩:=ih _ lon l t w wn rfl
      have stepL:=transfer vn weak
      have first:q^t*f^(P.costs x).length*v (P.head x)≤q^t*f^(P.costs l).length*w (P.head l):=by
        rw [lc,hw,List.length_cons,pow_succ]
        calc _=(q^t*f^ws.length)*(f*v (P.head x)):=by ring
             _≤_:=mul_le_mul_of_nonneg_left stepL (by positivity)
      have good:=pivots_mono G first u w ok
      have here i (m:i∈u):i∈P.carrier x:=lsub (um _ m)
      have silent:=survives Gfit u wn (P.head r) (fun m=>exc (um _ m))
      rw [lc] at ul
      by_cases clock:j+1≤t
      · let t':=t-(j+1)
        have sm:t'+(P.costs r).length<N:=by rw [rc,List.length_cons];dsimp [t'];omega
        let z:=endState G u w
        obtain ⟨y,yl,ym,ok2⟩:=ih _ sm r t' z (finalPos Gfit u wn) rfl
        have paid: q^(j+1)*v (P.head x)≤z (P.head r):=(transfer vn strong).trans silent
        have last:q^t*f^(P.costs x).length*v (P.head x)≤q^t'*f^(P.costs r).length*z (P.head r):=by
          have eq:t=t'+(j+1):=by dsimp [t'];omega
          rw [hw,rc,eq,pow_add]
          calc _=(q^t'*f^(j::ws).length)*(q^(j+1)*v (P.head x)):=by ring
               _≤_:=mul_le_mul_of_nonneg_left paid (by positivity)
        refine ⟨P.head x::(u++y),?_,?_,?_,(pivots_append ..).mpr ⟨?_,?_⟩⟩
        · rw [volume,ite_eq_left clock]; simp only [List.length_cons,List.length_append]
          rw [rc] at yl;change volume (t-(j+1)) (j::ws)≤_ at yl
          omega
        · intro i mem
          rcases List.mem_cons.mp mem with eq|h
          · exact eq ▸ P.contains x
          · rcases List.mem_append.mp h with hu|hy
            · exact here _ hu
            · exact rsub (ym _ hy)
        · simpa [hw] using val
        · simpa [hw,w,LongTails.Proofs.SeparableLogisticObtuse.next] using good
        · simpa [hw,z,w,LongTails.Proofs.SeparableLogisticObtuse.next] using pivots_mono G last y z ok2
      · refine ⟨P.head x::u,?_,?_,by simpa [hw] using val,by simpa [hw,w,LongTails.Proofs.SeparableLogisticObtuse.next] using good⟩
        · rw [volume,ite_eq_right clock];simp only [Nat.add_zero,List.length_cons];omega
        · intro i mem
          rcases List.mem_cons.mp mem with eq|inU
          · exact eq ▸ P.contains x
          · exact here _ inU

end TournamentFirings

namespace TournamentFirings

inductive Tree (ι:Type) where
  | leaf : ι→Tree ι
  | join : ℕ→Tree ι→Tree ι→Tree ι

namespace Tree
variable {ι:Type} [DecidableEq ι] {G:ι→ι→ℝ} {q f:ℝ}

def labels : Tree ι→Finset ι
  | leaf i=>{i}
  | join _ a b=>a.labels∪b.labels

def costs : Tree ι→List ℕ
  | leaf _=>[]
  | join c a b=>a.costs++b.costs++[c]

def lawful (G:ι→ι→ℝ) (q:ℝ) : Tree ι→ Prop
  | leaf _=>True
  | join c a b=>lawful G q a ∧ lawful G q b ∧ Disjoint a.labels b.labels ∧
    ∀i∈a.labels,∀j∈b.labels,G i j≤ -(q^(c+1))

structure Turn (G:ι→ι→ℝ) (q:ℝ) (t:Tree ι) where
  c:ℕ
  cs:List ℕ
  clock:t.costs=c::cs
  first:Bool→ι
  first_mem:∀b,first b∈t.labels
  edge:∀b,G (first b) (first (!b))≤ -(q^(c+1))
  distinct:∀b,first b ≠ first (!b)
  retain:Bool→Tree ι
  rest:∀b,(retain b).costs=cs
  stay:∀b,(retain b).labels⊆t.labels
  gone:∀b,first (!b)∉(retain b).labels
  law:∀b,(retain b).lawful G q

noncomputable def firstFork (sym:∀i j,G i j=G j i) (t:Tree ι) (ok:t.lawful G q) :
    {i:ι // t=leaf i} ⊕ Turn G q t := by
  induction t with
  | leaf i=>exact .inl ⟨i,rfl⟩
  | join c a b ia ib=>
    obtain ⟨oa,ob,ab,cross⟩:=ok
    rcases ia oa with ⟨i,rfl⟩|ta
    · rcases ib ob with ⟨j,rfl⟩|tb
      · let one z:=if z=true then j else i
        have ij:i≠j:=fun e=>Finset.disjoint_left.mp ab (show i∈(leaf i).labels by simp [labels]) (by simp [labels,e])
        refine .inr ⟨c,[],rfl,one,?_,?_,?_,fun z=>leaf (one z),fun _=>rfl,?_,?_,fun _=>trivial⟩
        · intro z;cases z <;> simp [labels,one]
        · intro z;cases z
          · exact cross i (by simp [labels]) j (by simp [labels])
          · simpa [one,sym j i] using cross i (by simp [labels]) j (by simp [labels])
        · intro z;cases z <;> simp [one,ij,Ne.symm ij]
        · intro z;cases z <;> simp [labels,one]
        · intro z;cases z <;> simp [labels,one,ij,Ne.symm ij]
      · refine .inr ⟨tb.c,tb.cs++[c],by simp [costs,tb.clock],tb.first,
          fun z=>Finset.mem_union_right _ (tb.first_mem z),tb.edge,tb.distinct,fun z=>join c (leaf i) (tb.retain z),?_,?_,?_,?_⟩
        · intro z;simp [costs,tb.rest z]
        · intro z e;change e∈(leaf i).labels∪(tb.retain z).labels→_;rintro he
          exact Finset.mem_union.mpr ((Finset.mem_union.mp he).imp_right (@tb.stay z e))
        · intro z h
          rcases Finset.mem_union.mp h with him|hin
          · exact Finset.disjoint_left.mp ab him (tb.first_mem _)
          · exact tb.gone _ hin
        · intro z;exact ⟨oa,tb.law _,Finset.disjoint_left.mpr (fun _ ea eb=>Finset.disjoint_left.mp ab ea (tb.stay _ eb)),fun i hi j hj=>cross i hi j (tb.stay _ hj)⟩
    · refine .inr ⟨ta.c,ta.cs++b.costs++[c],by simp [costs,ta.clock],ta.first,
        fun z=>Finset.mem_union_left _ (ta.first_mem z),ta.edge,ta.distinct,fun z=>join c (ta.retain z) b,?_,?_,?_,?_⟩
      · intro z;simp [costs,ta.rest z]
      · intro z e he;exact Finset.mem_union.mpr ((Finset.mem_union.mp he).imp_left (@ta.stay z e))
      · intro z h
        rcases Finset.mem_union.mp h with hin|hin
        · exact ta.gone _ hin
        · exact Finset.disjoint_left.mp ab (ta.first_mem _) hin
      · intro z;exact ⟨ta.law _,ob,Finset.disjoint_left.mpr (fun _ ea eb=>Finset.disjoint_left.mp ab (ta.stay _ ea) eb),fun i hi j hj=>cross i (ta.stay _ hi) j hj⟩

end Tree
end TournamentFirings

namespace TournamentFirings

variable {ι:Type} [Fintype ι] [DecidableEq ι] {G:ι→ι→ℝ} {q f σ:ℝ}

structure Book (G:ι→ι→ℝ) (q:ℝ) where
  tree:Tree ι
  law:tree.lawful G q
  side:Bool

noncomputable def Book.tip (sym:∀i j,G i j=G j i) (x:Book G q):ι :=
  match x.tree.firstFork sym x.law with
  | .inl v=>v.val
  | .inr w=>w.first x.side

noncomputable def fromTree (Gfit:Network G f σ) : Scheme G q f where
  X:=Book G q
  head:=Book.tip Gfit.symmetric
  carrier:=fun x=>x.tree.labels
  costs:=fun x=>x.tree.costs.dropLast
  contains:=by
    intro x
    unfold Book.tip;split
    · rename_i a _; obtain ⟨i,hi⟩:=a; change i∈x.tree.labels;rw [hi];simp [Tree.labels]
    · exact Tree.Turn.first_mem ..
  move:=by
    intro x j ws paid
    change x.tree.costs.dropLast=j::ws at paid
    cases τ:x.tree.firstFork Gfit.symmetric x.law with
    | inl z=>simp [z.property,Tree.costs] at paid
    | inr z=>
      obtain ⟨k,ks,cs⟩:∃k ks,z.cs=k::ks:=by
        cases eq:z.cs with
        | nil=>simp [z.clock,eq] at paid
        | cons k ks=>exact ⟨k,ks,rfl⟩
      rw [z.clock,cs,List.dropLast_cons_cons] at paid
      obtain ⟨cj,tail⟩:=List.cons.inj paid
      let l:=z.retain x.side
      have lw:=z.law x.side
      change l.lawful G q at lw
      have lc:l.costs=k::ks:=(z.rest x.side).trans cs
      cases ν:l.firstFork Gfit.symmetric lw with
      | inl one=>simp [one.property,Tree.costs] at lc
      | inr w=>
        have side:∃b,w.first b≠z.first x.side:=by
          by_cases eq:w.first true=z.first x.side
          · exact ⟨false,fun h=>w.distinct false (h.trans eq.symm)⟩
          · exact ⟨true,eq⟩
        obtain ⟨b,ne⟩:=side
        let xl:Book G q:=⟨l,lw,b⟩
        let xr:Book G q:=⟨x.tree,x.law,!x.side⟩
        have hl:xl.tip Gfit.symmetric=w.first b:=by simp only [Book.tip,xl,ν]
        have hr:xr.tip Gfit.symmetric=z.first (!x.side):=by simp only [Book.tip,xr,τ]
        have hx:x.tip Gfit.symmetric=z.first x.side:=by unfold Book.tip;rw [τ]
        refine ⟨xl,xr,?_,?_,z.stay _,fun _ i=>i,?_,?_,?_⟩
        · change l.costs.dropLast=ws
          rw [lc];exact tail
        · change x.tree.costs.dropLast=j::ws
          rw [z.clock,cs,List.dropLast_cons_cons,cj,tail]
        · rw [hr];exact z.gone _
        · rw [hx,hl];exact Gfit.floor _ _ ne
        · rw [hx,hr,←cj];exact z.edge _

end TournamentFirings

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
