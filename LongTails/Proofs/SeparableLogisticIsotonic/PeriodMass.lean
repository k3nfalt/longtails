import LongTails.Proofs.SeparableLogisticIsotonic.PeriodIndex
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEmpirical
namespace LogisticRenewal.Period.Clock
noncomputable section
variable {n m:ℕ} (sel:Fin m→Bool)
abbrev Active (sel:Fin m→Bool):= {j:Fin m // sel j=true}
def fineAt (j:Active sel) (i:Fin n): Fin (ends n sel m):=tick n sel j.val i (by rw [width_eq,j.property];exact i.isLt.le)
def encode (p:Fin m⊕(Active sel×Fin n)):Fin (ends n sel m):=Sum.elim (outerTime sel) (fun x=>fineAt sel x.1 x.2) p

lemma bijective : Function.Bijective (encode (n:=n) sel):=by
  let map := encode (n:=n) sel
  change Function.Bijective map
  have fo (x:Active sel×Fin n):phase n sel (map (.inr x))=some x.2 :=decode_fine sel x.1.1 x.1.2 x.2
  have oo (j:Fin m):phase n sel (map (.inl j))=none :=decode_outer n sel j
  constructor
  · intro a b eq
    cases a with
    | inl j=>cases b with
      | inl i=>
        have h:=congrArg (block n sel) eq
        have l:=(inverse n sel j _ le_rfl).1;have r:=(inverse n sel i _ le_rfl).1
        exact congrArg Sum.inl (l.symm.trans (h.trans r))
      | inr x=>have h:=(oo j).symm.trans ((congrArg (phase n sel) eq).trans (fo x));contradiction
    | inr x=>cases b with
      | inl i=>have h:=(fo x).symm.trans ((congrArg (phase n sel) eq).trans (oo i));contradiction
      | inr y=>
        have left:(x.1:Fin m)=y.1:=by
          have eq2:=congrArg (block n sel) eq
          exact (inverse n sel x.1.1 x.2 (by rw [width_eq,x.1.2];exact x.2.isLt.le)).1.symm.trans
            (eq2.trans (inverse n sel y.1.1 y.2 (by rw [width_eq,y.1.2];exact y.2.isLt.le)).1)
        have right:=Option.some.inj ((fo x).symm.trans ((congrArg (phase n sel) eq).trans (fo y)))
        exact congrArg Sum.inr (Prod.ext (Subtype.ext left) right)
  · intro t;cases h:phase n sel t with
    | none=>
      have z:row sel t=.inr (block n sel t):=by simp [row,h]
      exact ⟨.inl _,((outer_unique sel t _).mp z).symm⟩
    | some i=>
      obtain ⟨s,idx⟩:=fine_tick sel t i h
      refine ⟨.inr (⟨_,s⟩,i),Fin.ext ?_⟩
      change ends n sel (block n sel t)+i.val=t.val;rw [←idx];exact (locate n sel t).1

lemma sum_doses (a:Fin m→ℝ) (f:Fin n→ℝ):
    (∑t:Fin (ends n sel m),Sum.elim f a (row sel t))=
      (∑j:Fin m,a j)+(Fintype.card (Active sel):ℝ)*(∑i:Fin n,f i):=by
  classical
  let map:=encode (n:=n) sel
  let eq:=Equiv.ofBijective map (bijective sel)
  rw [←eq.sum_comp (fun t=>Sum.elim f a (row sel t)),Fintype.sum_sum_type,Fintype.sum_prod_type]
  have ou (j:Fin m):Sum.elim f a (row sel (eq (.inl j)))=a j:=by
    change Sum.elim f a (row sel (outerTime sel j))=a j;rw [(outer_unique sel _ j).mpr rfl];rfl
  have fi (j:Active sel) (i:Fin n):Sum.elim f a (row sel (eq (.inr (j,i))))=f i:=by
    change Sum.elim f a (row sel (fineAt sel j i))=f i;rw [row];simp only [fineAt,decode_fine sel j.1 j.2 i,Sum.elim_inl]
  simp_rw [ou,fi];simp
end
end LogisticRenewal.Period.Clock
