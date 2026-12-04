import LongTails.Proofs.SeparableLogisticIsotonic.PeriodTableLedger
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period LogisticRenewal.Period.Clock
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
variable (C:X.CoarseBank) (F:X.FineBank) (α δ κ z:ℝ) (zp:0<z)
local notation "Z" => X.table C F α δ κ z zp
lemma trueMass :
    (∑j,(Z).a j)+(Fintype.card (Active (Z).select):ℝ)*(∑i,(Z).f i)≤z*(64*c*A):=by
  rw [X.fineMass C F α δ κ z zp]
  have id:(∑j:Fin X.G.N,if X.G.outerPick j=true then 4*X.F else 0)=(Fintype.card (Active X.G.outerPick):ℝ)*(4*X.F):=by
    classical
    rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul]
    congr 2;exact (Fintype.card_subtype _).symm
  have split:(∑j:Fin X.G.N,X.G.r j)=(∑j:Fin X.G.N,X.G.p j)-(Fintype.card (Active X.G.outerPick):ℝ)*(4*X.F):=by simp only [Groups.r,Finset.sum_sub_distrib,id]
  change (∑j:Fin X.G.N,z*X.G.r j)+(Fintype.card (Active X.G.outerPick):ℝ)*(z*(4*X.F))≤_
  rw [←Finset.mul_sum,split,Fin.sum_univ_eq_sum_range X.G.p];nlinarith only [mul_le_mul_of_nonneg_left X.doses zp.le]
lemma labelMass : (∑j,(Z).a j)+(∑i,(Z).f i)≤z*(64*c*A):=by
  have cmp:1≤(Fintype.card (Active (Z).select):ℝ):=by
    obtain ⟨j⟩:=Fintype.card_pos_iff.mp X.sel
    have filled:Nonempty (Active (Z).select):=⟨⟨j.val,j.property⟩⟩
    exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr filled))
  have nn:0≤∑i,(Z).f i:=by rw [X.fineMass C F α δ κ z zp];exact mul_nonneg zp.le (by linarith only [X.fp])
  have q:=X.trueMass C F α δ κ z zp
  exact le_trans (add_le_add (le_refl _) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right cmp nn)) q
lemma callUpper (fp:∀i,1≤(Z).f i) (ap:∀j,1≤(Z).a j):
    (Clock.ends (X.fine.N+1) (Z).select X.G.N:ℝ)≤z*(64*c*A):=by
  have q:=(Clock.sum_doses (Z).select (Z).a (Z).f).trans_le (X.trueMass C F α δ κ z zp)
  have p:(∀t:Fin (Clock.ends (X.fine.N+1) (Z).select X.G.N),1≤Sum.elim (Z).f (Z).a (Clock.row (Z).select t)):=by
    intro t;cases e:Clock.row (Z).select t with | inl i=>exact fp i | inr j=>exact ap j
  have comp:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>p t);simpa using comp.trans q
lemma callLower : Fintype.card (Active X.G.outerPick)*(X.fine.N+1)≤Clock.ends (X.fine.N+1) (Z).select X.G.N:=by
  rw [Clock.duration,Fintype.card_subtype]
  rw [Nat.mul_comm];exact Nat.le_add_left _ _
end
end LogisticRenewal.Motif.Segments.Choice
