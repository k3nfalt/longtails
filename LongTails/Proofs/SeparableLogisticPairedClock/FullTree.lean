import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentDuration
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFirings
namespace LongTails.Proofs.SeparableLogisticPairedClock
variable {ι:Type} [Fintype ι] [DecidableEq ι] {G:ι→ι→ℝ} {q f s:ℝ}
lemma completeTree (net:Network G f s)(q0:0≤q)(q1:q≤1)(f1:f≤1)
    (x:Book G q)(t:ℕ)(v:ι→ℝ)(vn:∀i,0≤v i):
    ∃l:List ι,volume t x.tree.costs≤l.length ∧ (∀i∈l,i∈x.tree.labels) ∧
      pivots G (q^t*f^x.tree.costs.length*v (x.tip net.symmetric)) l v:=by
  generalize bound:t+x.tree.costs.length=N
  induction N using Nat.strong_induction_on generalizing x t v with
  | h N ih =>
    let i:=x.tip net.symmetric
    let d:=q^t*f^x.tree.costs.length*v i
    have f0:=net.angle
    have first:d≤v i:=by
      have a:=mul_le_mul (pow_le_one₀ q0 q1 (n:=t)) (pow_le_one₀ f0 f1 (n:=x.tree.costs.length)) (pow_nonneg f0 _) zero_le_one
      simpa [d] using mul_le_mul_of_nonneg_right a (vn i)
    cases cut:x.tree.firstFork net.symmetric x.law with
    | inl leaf=>
      have same:i=leaf.val:=by simp only [i,Book.tip,cut]
      refine ⟨[i],?_,?_,first,trivial⟩
      · rw [leaf.property];simp [Tree.costs,volume]
      · intro j mem;simpa only [List.mem_singleton] using (show j=i from List.mem_singleton.mp mem) ▸ (by rw [leaf.property,same];simp [Tree.labels]:i∈x.tree.labels)
    | inr z=>
      have who:i=z.first x.side:=by simp only [i,Book.tip,cut]
      let w:=next G i v
      have wn:=nextPos net i vn
      let inside:=z.retain x.side
      have cost:inside.costs=z.cs:=z.rest x.side
      have law:=z.law x.side
      have small:t+inside.costs.length<N:=by rw [z.clock,List.length_cons] at bound;rw [cost];omega
      obtain ⟨u,ulen,mem,walk⟩:∃u:List ι,volume t z.cs≤1+u.length ∧ (∀j∈u,j∈inside.labels) ∧ pivots G d u w:=by
        cases nextFork:inside.firstFork net.symmetric law with
        | inl endLeaf=>
          have nil:z.cs=[]:=by rw [←cost,endLeaf.property];rfl
          exact ⟨[],by simp [nil,volume],by simp,trivial⟩
        | inr inner=>
          obtain ⟨side,ne⟩:∃b,inner.first b≠i:=by
            by_cases eq:inner.first true=i
            · exact ⟨false,fun h=>inner.distinct false (h.trans eq.symm)⟩
            · exact ⟨true,eq⟩
          let y:Book G q:=⟨inside,law,side⟩
          have head:y.tip net.symmetric=inner.first side:=by simp only [y,Book.tip,nextFork]
          obtain ⟨u,size,rows,hist⟩:=ih _ small y t w wn rfl
          have reach:f*v i≤w (y.tip net.symmetric):=by rw [head];exact transfer vn (net.floor _ _ ne)
          have price:d≤q^t*f^y.tree.costs.length*w (y.tip net.symmetric):=by
            change _≤q^t*f^inside.costs.length*w (y.tip net.symmetric)
            rw [cost];dsimp only [d];rw [z.clock,List.length_cons,pow_succ]
            calc _ = (q^t*f^z.cs.length)*(f*v i):=by ring
                 _ ≤ _:=mul_le_mul_of_nonneg_left reach (by positivity)
          change volume t inside.costs≤u.length at size
          rw [cost] at size
          exact ⟨u,by omega,rows,pivots_mono _ price _ _ hist⟩
      let right:Book G q:=⟨x.tree,x.law,!x.side⟩
      have rightHead:right.tip net.symmetric=z.first (!x.side):=by simp only [right,Book.tip,cut]
      have here(j)(jm:j∈u):j∈x.tree.labels:=z.stay _ (mem _ jm)
      have im:i∈x.tree.labels:=who ▸ z.first_mem _
      by_cases fits:z.c+1≤t
      · let t':=t-(z.c+1)
        have dec:t'+right.tree.costs.length<N:=by change t'+x.tree.costs.length<N;dsimp only [t'];omega
        let final:=endState G u w
        obtain ⟨l,llen,items,done⟩:=ih _ dec right t' final (finalPos net u wn) rfl
        have outside:right.tip net.symmetric∉u:=by rw [rightHead];intro hm;exact z.gone _ (mem _ hm)
        have deposit:q^(z.c+1)*v i≤final (right.tip net.symmetric):=by
          refine (transfer vn (a:=q^(z.c+1)) (i:=i) (j:=right.tip net.symmetric) ?_).trans (survives net u wn _ outside)
          rw [who,rightHead];exact z.edge _
        have price:d≤q^t'*f^right.tree.costs.length*final (right.tip net.symmetric):=by
          have eq:t=t'+(z.c+1):=by dsimp only [t'];omega
          dsimp only [d];rw [eq,pow_add]
          calc _=(q^t'*f^right.tree.costs.length)*(q^(z.c+1)*v i):=by change _=(q^t'*f^x.tree.costs.length)*_;ring
               _≤_:=mul_le_mul_of_nonneg_left deposit (by positivity)
        refine ⟨i::(u++l),?_,?_,first,(pivots_append ..).mpr ⟨walk,pivots_mono _ price _ _ done⟩⟩
        · change volume t' x.tree.costs≤l.length at llen;rw [z.clock] at llen ⊢
          rw [volume,ite_eq_left fits];simp only [List.length_cons,List.length_append]
          dsimp only [t'] at llen;omega
        · intro j jm;rcases List.mem_cons.mp jm with eq|jl
          · exact eq ▸ im
          · exact (List.mem_append.mp jl).elim (here j) (items j)
      · refine ⟨i::u,?_,?_,first,walk⟩
        · rw [z.clock,volume,ite_eq_right fits];simp only [List.length_cons,Nat.add_zero];omega
        · intro j jm;exact (List.mem_cons.mp jm).elim (fun h=>h ▸ im) (here j)
end LongTails.Proofs.SeparableLogisticPairedClock
