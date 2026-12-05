import LongTails.Proofs.SeparableLogisticScalarGrouping

namespace LongTails.Proofs.SeparableLogisticScalarSelection

open SeparableLogisticScalarReceipt SeparableLogisticScalarChunks SeparableLogisticScalarCoverage SeparableLogisticScalarLottery

def easy {a:ℕ→ℝ} {t:ℕ} (Q:Optimizer a t) (C:ℝ) :=
  4*fee a t Q.v≤3*C ∨ C≤4*(∑i∈(Finset.range t).filter (fun i=>4≤a i*Q.v i),(a i*Q.v i)^2)

lemma choose_many {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty X] (ok:X→Y→Prop) [DecidableRel ok] (B:ℝ)
    (input:∀y,(Fintype.card X:ℝ)≤B*(∑x:X,if ok x y then (1:ℝ) else 0)) :
    ∃x,(Fintype.card Y:ℝ)≤B*((Finset.univ.filter (ok x)).card:ℝ) := by
  classical
  by_contra! no
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun (y:Y) _=>input y)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at total
  rw [Finset.sum_comm] at total
  have cell x:(∑y:Y,if ok x y then (1:ℝ) else 0)=((Finset.univ.filter (ok x)).card:ℝ) := by
    simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [cell] at total
  rw [Finset.mul_sum] at total
  have lt:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun (x:X) _=>no x)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lt
  linarith only [lt,total,mul_comm (Fintype.card Y:ℝ) (Fintype.card X:ℝ)]

end LongTails.Proofs.SeparableLogisticScalarSelection
