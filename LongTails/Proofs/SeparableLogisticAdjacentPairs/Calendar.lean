import LongTails.Proofs.SeparableLogisticPairedClock.Index
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFirings
namespace LongTails.Proofs.SeparableLogisticAdjacentPairs
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {G:ι→ι→ℝ} {q f σ:ℝ}
def chain {m:ℕ}(tag:Fin m×Bool ≃ ι)
    (strong:∀a b,G (tag (a,b)) (tag (a,!b))≤ -q)
    (send:∀(a j:Fin m),a.val+1=j.val→∀b,G (tag (a,b)) (tag (j,!b))≤ -f):Scheme G q f where
  X:=Fin m×Bool
  head:=tag
  carrier:=fun x=>Finset.univ.filter (fun i=>x.1.val≤(tag.symm i).1.val)
  costs:=fun x=>List.replicate (m-1-x.1.val) 0
  contains:=by intro x;simp
  move:=by
    intro x j ws hw
    let h:=m-1-x.1.val
    have hn:h=ws.length+1:=by simpa only [List.length_replicate,List.length_cons] using congrArg List.length hw
    have more:x.1.val+1<m:=by dsimp only [h] at hn;omega
    let next:Fin m:=⟨x.1.val+1,more⟩
    let l:Fin m×Bool:=(next,!x.2)
    let r:Fin m×Bool:=(x.1,!x.2)
    have cut:m-1-x.1.val=(m-1-next.val)+1:=by dsimp only [next];omega
    rw [cut,List.replicate_succ,List.cons.injEq] at hw
    obtain ⟨z,rest⟩:=hw
    refine ⟨l,r,rest,?_,?_,?_,?_,send _ next rfl _,?_⟩
    · dsimp only [r];rw [cut,List.replicate_succ,rest,←z]
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      exact (Nat.le_succ _).trans hi
    · exact fun _ hi=>hi
    · simp only [Finset.mem_filter,Equiv.symm_apply_apply,Finset.mem_univ,true_and,l,r,next]
      omega
    · rw [←z,pow_one]
      exact strong _ _

lemma histories {m:ℕ}(mp:0<m)(tag:Fin m×Bool ≃ ι){f₀:ℝ}(net:Network G f₀ σ)
    (q0:0≤q)(q1:q≤1)(f0:0≤f)(f1:f≤1)
    (strong:∀a b,G (tag (a,b)) (tag (a,!b))≤ -q)
    (send:∀(a j:Fin m),a.val+1=j.val→∀b,G (tag (a,b)) (tag (j,!b))≤ -f)(t T:ℕ)
    (lim:T≤(t+(m-1)).choose (m-1)):
    ∃i:ι,∀v:ι→ℝ,(∀j,0≤v j)→∃l:List ι,l.length=T ∧ pivots G (q^t*f^(m-1)*v i) l v:=by
  let p:=chain tag strong send
  let x:Fin m×Bool:=(⟨0,mp⟩,false)
  refine ⟨tag x,?_⟩
  intro v vn
  obtain ⟨l,len,_,pv⟩:=realization p net q0 q1 f0 f1 x t v vn
  have cs:p.costs x=List.replicate (m-1) 0:=by simp [p,x,chain]
  rw [cs] at len pv
  have a:=weightedCount t (List.replicate (m-1) 0)
  simp [rows] at a
  have le:T≤l.length:=lim.trans (a.trans len)
  refine ⟨l.take T,by simp [le],pivots_take _ ?_⟩
  simp only [List.length_replicate] at pv
  exact pv
end LongTails.Proofs.SeparableLogisticAdjacentPairs
