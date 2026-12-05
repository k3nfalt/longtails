import LongTails.Proofs.SeparableLogisticIsotonic.PeriodClock
namespace LogisticRenewal.Period.Clock
noncomputable section
variable {n m:ℕ} (sel:Fin m→Bool)

def row (t:Fin (ends n sel m)):Fin n⊕Fin m:=match phase n sel t with
  | some i=>.inl i
  | none=>.inr (block n sel t)
def outerTime (j:Fin m):Fin (ends n sel m):=tick n sel j (width n sel j) le_rfl
lemma outer_unique (t:Fin (ends n sel m)) (j:Fin m):
    row sel t=.inr j ↔ t=outerTime sel j:=by
  constructor
  · intro h
    cases q:phase n sel t with
    | some i=>simp [row,q] at h
    | none=>
      have eq:block n sel t=j:=by simpa [row,q] using h
      apply Fin.ext;change t.val=ends n sel j+width n sel j
      rw [←eq,←outer_tick n sel t q];exact (locate n sel t).1.symm
  · rintro rfl;rw [row,outerTime,decode_outer];exact congrArg Sum.inr (inverse n sel j _ le_rfl).1
def fineTime (fallback:Fin (ends n sel m)) (e:ℕ) (i:Fin n):Fin (ends n sel m):=
  if h:e<m then let j:Fin m:=⟨e,h⟩;if hx:sel j=true then tick n sel j i (by rw [width_eq,hx];exact i.isLt.le) else fallback else fallback
lemma fine_unique (fallback t:Fin (ends n sel m)) (i:Fin n) (h:row sel t=.inl i):
    fineTime sel fallback (block n sel t) i=t:=by
  cases q:phase n sel t with
  | none=>simp [row,q] at h
  | some x=>
    have eq:x=i:=by simpa [row,q] using h
    subst x;obtain ⟨active,offi⟩:=fine_tick sel t i q
    unfold fineTime;split
    · dsimp only;split
      · apply Fin.ext; change ends n sel (block n sel t)+i.val=t.val;rw [←offi];exact (locate n sel t).1
      · contradiction
    · exact False.elim (by omega)
lemma past_outer (a:Fin m→ℝ) (f:Fin n→ℝ) (t:Fin (ends n sel m)) (i:Fin n) (hot:row sel t=.inl i) (j:Fin m):
    (∑s:Fin (ends n sel m),if s<t ∧ row sel s=.inr j then Sum.elim f a (row sel s) else 0)=if j<block n sel t then a j else 0:=by
  classical
  have unique (s:Fin (ends n sel m)):=outer_unique sel s j
  have off:phase n sel t≠none:=by rintro e;simp [row,e] at hot
  have earlier:=outer_before_fine sel t j off
  change outerTime sel j<t ↔ _ at earlier
  let k:Fin (ends n sel m):=outerTime sel j
  have eval:row sel k=.inr j:=(unique _).mpr rfl
  rw [Finset.sum_eq_single k]
  · dsimp only [k];rw [eval];simp only [and_true,Sum.elim_inr];by_cases h:j<block n sel t <;> simp [earlier,h]
  · intro s _ ne;have h:row sel s≠.inr j:=fun eq=>ne ((unique _).mp eq);simp [h]
  · simp
lemma label_count:(Fintype.card (Fin n⊕Fin m))=n+m:=by simp
lemma duration (n:ℕ) (sel:Fin m→Bool):
    ends n sel m=m+n*(Finset.univ.filter (fun j:Fin m=>sel j=true)).card:=by
  have formula (k:ℕ):ends n sel k=k+∑i∈Finset.range k,width n sel i:=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [ends,Finset.sum_range_succ,ih];omega
  rw [formula,←Fin.sum_univ_eq_sum_range]
  simp_rw [width_eq]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm];rfl
end
end LogisticRenewal.Period.Clock
