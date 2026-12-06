import LongTails.Proofs.SeparableLogisticPairedClock.Forest
open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticPairedClock
noncomputable section
def index (r m:ℕ)(h:r=2*m):Fin m×Bool ≃ Fin r:=
  Fintype.equivOfCardEq (by simp [h,Nat.mul_comm])
def mate (r m:ℕ)(h:r=2*m)(i:Fin r):Fin r:=
  let e:=index r m h
  e ((e.symm i).1,!(e.symm i).2)
lemma involutive (r m:ℕ)(h:r=2*m):Function.Involutive (mate r m h):=by
  intro i
  simp [mate]
lemma different (r m:ℕ)(h:r=2*m)(i:Fin r):mate r m h i≠i:=by
  intro eq
  let e:=index r m h
  have ne:=congrArg (fun j=>(e.symm j).2) eq
  change (e.symm (e ((e.symm i).1,!(e.symm i).2))).2=(e.symm i).2 at ne
  rw [e.symm_apply_apply] at ne
  cases (e.symm i).2 <;> simp_all
lemma mate_tag (r m:ℕ)(h:r=2*m)(i:Fin m):mate r m h ((index r m h) (i,false))=(index r m h) (i,true):=by
  simp [mate]
lemma histories {r m:ℕ}(eq:r=2*m)(mp:0<m){G:Fin r→Fin r→ℝ}{q f s:ℝ}
    (net:Network G f s)(edge:∀i,G i (mate r m eq i)≤ -q)(K:ℕ)(kp:0<K)(weak:q^K≤f)
    (q0:0≤q)(q1:q≤1)(f1:f≤1)(b T:ℕ)
    (count:K^(m-1)*T≤(b+(r-1)).choose (r-1)):
    ∃head:Fin r,∀v:Fin r→ℝ,(∀j,0≤v j)→∃l:List (Fin r),l.length=T ∧
      pivots G (q^b*f^(r-1)*v head) l v:=by
  cases hs:List.finRange m with
  | nil=>have z:=(show (List.finRange m).length=m from List.length_finRange);rw [hs] at z;simp at z;omega
  | cons i js=>
    have len:=(show (List.finRange m).length=m from List.length_finRange)
    rw [hs,List.length_cons] at len
    have d:2*js.length+1=r-1:=by omega
    have left:js.length=m-1:=by omega
    have w:(K-1)+1=K:=by omega
    let e:=index r m eq
    have good(j):G (e (j,false)) (e (j,true))≤ -q:=by rw [←mate_tag r m eq j];exact edge _
    obtain ⟨head,words⟩:=forestClock net e e.injective good (K-1) (w ▸ weak) i js (hs ▸ List.nodup_finRange m) q0 q1 f1 b
    refine ⟨head,?_⟩
    intro v nonneg
    obtain ⟨u,size,marks⟩:=words v nonneg
    rw [d,w,left] at size
    have tu:T≤u.length:=Nat.le_of_mul_le_mul_left (count.trans size) (pow_pos kp _)
    exact ⟨u.take T,by simp [List.length_take,tu],pivots_take _ (by simpa only [d] using marks)⟩
end
end LongTails.Proofs.SeparableLogisticPairedClock
