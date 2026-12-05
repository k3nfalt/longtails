import LongTails.Proofs.SeparableLogisticScalarCoverage

namespace LongTails.Proofs.SeparableLogisticScalarLottery

open SeparableLogisticScalarChunks SeparableLogisticScalarCoverage

abbrev Coins (N:ℕ):=Fin (N+1)→Bool

noncomputable def label {a:ℕ→ℝ} {N:ℕ} {b:ℝ} (Q:Partition a N b) (i:ℕ) : Fin (N+1) :=
  ⟨cell Q i,by
    have len:Q.length≤N:=(Q.inc.id_le Q.length).trans_eq Q.last
    by_cases hi:i<N
    · have:= (inside Q hi).1;omega
    · simp only [cell,dite_eq_right hi];omega⟩

end LongTails.Proofs.SeparableLogisticScalarLottery
