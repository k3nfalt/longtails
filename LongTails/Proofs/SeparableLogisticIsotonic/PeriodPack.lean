import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEvaluate
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodMass
import LongTails.Proofs.SeparableLogisticPeriodicSchedule
namespace LogisticRenewal.Period.Pack
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period.Clock
open LongTails.Proofs.SeparableLogisticPeriodicSchedule LongTails.Proofs.SeparableLogisticPeriodicReplay
open LongTails.Proofs.SeparableLogisticPeriodicCalibration
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
def reprRow : (Fin n⊕Fin m)≃ Row (Fin n) Empty m where
  toFun:=Sum.map id Sum.inl
  invFun:=Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim)
  left_inv:=by rintro (i|j) <;> rfl
  right_inv:=by rintro (i|j|e) <;> first | rfl | exact e.elim
def schedule (hm:0<m) (fp:∀i,0<A.f i) (big:∀j,1≤A.a j):Schedule (ends n A.select m) m (Fin n) Empty where
  a t:=A.dose (row A.select t)
  row t:=reprRow (row A.select t)
  marker:=A.a
  site:=fineTime A.select (outerTime A.select ⟨0,hm⟩)
  when_:=Sum.elim (outerTime A.select) Empty.elim
  epoch t:=block n A.select t
  nonneg t:=by cases h:row A.select t with
               | inl i=>exact (fp i).le
               | inr j=>exact (by linarith only [big j]:0≤A.a j)
  big:=big
  epochs t:=(block n A.select t).isLt.le
  fine t i h:=fine_unique A.select _ t i (reprRow.injective (show reprRow _=reprRow (.inl i) from h))
  coarse t j h:=by cases j with
                   | inl j=>exact ((outer_unique A.select t j).mp (reprRow.injective (show reprRow _=reprRow (.inr j) from h))).symm
                   | inr e=>exact e.elim
  fired t i h j:=by
    have q:row A.select t=.inl i:=reprRow.injective (show reprRow _=reprRow (.inl i) from h)
    have equiv (s:Fin (ends n A.select m)): reprRow (row A.select s)=Sum.inr (Sum.inl j)↔row A.select s=.inr j:=by
      change reprRow (row A.select s)=reprRow (.inr j)↔_;exact reprRow.injective.eq_iff
    simp only [LongTails.Proofs.SeparableLogisticPeriodicSchedule.past,equiv]
    exact past_outer A.select A.a A.f t i q j

lemma bank_score (hm:0<m) (ctrl:A.Controls) (big:∀j,1≤A.a j) (b:Fin n→ℝ) (p:Fin m→ℝ)
    (t:Fin (ends n A.select m)) (i:Fin n⊕Fin m):
    base (fun j=>⟪A.warmer (A.arrival 0) b p, A.vec (reprRow.symm j)⟫) (schedule A hm ctrl.fp big).a
       (schedule A hm ctrl.fp big).row (fun j k=>⟪A.vec (reprRow.symm j),A.vec (reprRow.symm k)⟫) t (reprRow i)=A.raw b p t i:=by
  simp only [base,schedule,Equiv.symm_apply_apply,Table.raw,A.gradient_score]

end
end LogisticRenewal.Period.Pack
