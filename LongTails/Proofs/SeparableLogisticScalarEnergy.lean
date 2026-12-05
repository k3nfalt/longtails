import LongTails.Proofs.SeparableLogisticScalarLottery
import LongTails.Proofs.SeparableLogisticScalarOptimum

namespace LongTails.Proofs.SeparableLogisticScalarEnergy

open SeparableLogisticScalarChunks SeparableLogisticScalarCoverage SeparableLogisticScalarLottery
open LogisticRenewal.Isotonic

lemma same {a:ℕ→ℝ} {N s i j:ℕ} {b:ℝ} (Q:Partition a N b)
    (jl:j<Q.length) (x:s∈Finset.Ico (Q.stop j) (Q.stop (j+1))) (it:i∈Finset.Ico (Q.stop j) (Q.stop (j+1))) :
    label Q s=label Q i := by
  have own (v) (vv:v∈Finset.Ico (Q.stop j) (Q.stop (j+1))):cell Q v=j := by
    obtain ⟨sv,ve⟩:=Finset.mem_Ico.mp vv
    have en:Q.stop (j+1)≤N:=(Q.valid j jl).2.1
    obtain ⟨_,mem⟩:=inside Q (ve.trans_le en)
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp mem
    rcases lt_trichotomy (cell Q v) j with h|h|h
    · exact False.elim ((not_lt_of_ge (le_trans (Q.inc.monotone h) sv)) hi)
    · exact h
    · exact False.elim ((not_lt_of_ge (le_trans (Q.inc.monotone h) lo)) ve)
  exact Fin.ext ((own s x).trans (own i it).symm)

noncomputable def factor {a:ℕ→ℝ} {N:ℕ} {b:ℝ} (Q:Partition a N b) (p:Coins N) (i:ℕ) : ℝ := by
  classical exact if p (label Q i)=true ∧ usable Q i N then 4 else 1

end LongTails.Proofs.SeparableLogisticScalarEnergy
