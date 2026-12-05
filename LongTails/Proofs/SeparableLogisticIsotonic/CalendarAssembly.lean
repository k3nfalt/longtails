import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [DecidableEq J]
variable (A : Trace I E) (B : Trace J F) {ell G : ℝ} (h : Room A B ell G)

lemma clock {k a b : ℕ} (before : k < (a+1)*b) :
    k/(a+1)<b ∧ k%(a+1)≤a ∧
    (k+1=(a+1)*b ↔ k%(a+1)=a ∧ k/(a+1)+1=b) := by
  have q := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ a)).mpr ((Nat.mul_comm _ _ ▸ before) : k < b*(a+1))
  have r : k%(a+1) < a+1 := Nat.mod_lt _ (Nat.zero_lt_succ a)
  have d := Nat.mod_add_div k (a+1)
  refine ⟨q,by omega,?_,?_⟩
  · intro final
    have nxt := index (T:=a) (k:=k)
    rw [final] at nxt
    simp only [Nat.mul_mod_right,Nat.mul_div_cancel_left _ (Nat.zero_lt_succ a)] at nxt
    by_cases e : k%(a+1)=a
    · exact ⟨e,by simpa [e] using nxt.2.symm⟩
    · simp [e] at nxt
  · rintro ⟨r,q⟩
    rw [←q,Nat.mul_add,Nat.mul_one]
    omega

omit [DecidableEq J] in
lemma start : point A B ell 0 = 0 := by
  have ne := (Nat.mul_pos (Nat.zero_lt_succ A.length) B.nonempty).ne'
  simp [point,ne.symm,A.origin,B.origin,combine]

omit [DecidableEq J] in
lemma finish : point A B ell ((A.length+1)*B.length) = combine (ell • A.axis) (B.pos B.length) := by
  simp [point]

omit [DecidableEq J] in
lemma lastEvent {k : ℕ} (before : k<(A.length+1)*B.length) :
    event A B k=Sum.inr B.last ↔ k+1=(A.length+1)*B.length := by
  obtain ⟨qb,ra,e⟩:=clock before
  rw [e,event]
  split
  · rename_i small
    simp [Nat.ne_of_lt small]
  · rename_i same
    have r:k%(A.length+1)=A.length:=by omega
    simp [r,B.endEvent _ qb]

include h in
lemma moves {k : ℕ} (before : k<(A.length+1)*B.length) :
    point A B ell (k+1)=point A B ell k+
      pulse A B ell (event A B k) • feature A B ell (event A B k) := by
  obtain ⟨qb,ra,last⟩:=clock before
  obtain ⟨rm,dv⟩:=index (k:=k) (T:=A.length)
  have previous : point A B ell k = combine (A.pos (k%(A.length+1))) (B.pos (k/(A.length+1))) := ite_eq_right before.ne
  rw [previous]
  by_cases s : k%(A.length+1)<A.length
  · have ne := Nat.ne_of_lt s
    have pre : k+1≠(A.length+1)*B.length := fun e => ne (last.mp e).1
    rw [point,ite_eq_right pre,event,ite_eq_left s]
    simp only [rm,dv,ite_eq_right ne,A.move _ s,pulse,feature,Sum.elim_inl]
    apply WithLp.ofLp_injective 2
    simp [combine]
  · have endA : k%(A.length+1)=A.length := by omega
    let j:=B.event (k/(A.length+1))
    have e:=fires A.axis (A.pos A.length) (B.row j) (B.pos (k/(A.length+1)))
      (h.positive j _ (pitch_mem B ell j))
    rw [event,ite_eq_right s,endA]
    change _=combine (A.pos A.length) _+mass A.axis _ _ _ • macroRow A.axis _ _ _ _
    rw [e]
    have hn:=B.endEvent _ qb
    by_cases done:k+1=(A.length+1)*B.length
    · have final:= (last.mp done).2
      have jj:j=B.last:=hn.mpr final
      rw [done,finish,←B.move _ qb,final]
      simp [pitch,jj]
    · have other:j≠B.last:=fun e =>done (last.mpr ⟨endA,hn.mp e⟩)
      rw [point,ite_eq_right done,rm,dv,ite_eq_left endA,ite_eq_left endA,A.origin,B.move _ qb]
      simp [pitch,other,j]

lemma contact {k : ℕ} (before : k<(A.length+1)*B.length) :
    ⟪point A B ell k,feature A B ell (event A B k)⟫=threshold A B ell (event A B k) := by
  obtain ⟨qb,ra,_⟩:=clock before
  rw [point,ite_eq_right before.ne,event]
  split
  · rename_i sm
    simp only [feature,threshold,Sum.elim_inl,dot,inner_zero_right,add_zero];exact A.active _ sm
  · rename_i neg
    have eq:k%(A.length+1)=A.length:=by omega
    apply sub_eq_zero.mp
    simp only [feature,threshold,Sum.elim_inr,CalendarProduct.read,eq,B.active _ qb,sub_self,inner_zero_left,mul_zero,add_zero,zero_div]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
