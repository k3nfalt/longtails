import LongTails.Theorems.SeparableLogisticPublicDataGD
import LongTails.TemplateLowerBound
import LongTails.Setups.SeparableLogisticLossGDPublicData
import LongTails.Proofs.SeparableLogisticPublicObstruction
import LongTails.Proofs.SeparableLogisticPublicSelection
import LongTails.Proofs.SeparableLogisticPublicExecution

open OracleTemplate Set
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicSelection
open LongTails.Proofs.SeparableLogisticPublicExecution
open LongTails.Theorems.SeparableLogisticPublicDataGD (Naturals uncertifiedSteps)

namespace LongTails.Theorems.SeparableLogisticPublicDataGDLowerBound

noncomputable def budget : (let S := LongTails.Setups.SeparableLogisticLossGDPublicData.spec
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  (⨅ k : {k : Naturals // ∃ η : ℝ, 0 < η ∧ η ∈ uncertifiedSteps p k}, k.val) - 1

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGDPublicData.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  refine ⟨(),exactOracle p,fun _ _ _ => rfl,failure p η b ?_⟩
  intro j hj
  have hB : b (0 : Fin 1) ≤ count p - 1 :=
    (hb (0 : Fin 1)).trans_eq (congrArg (fun k : ℕ => k-1) (count_as_inf p))
  have hpos := count_pos p hp
  by_contra! hh
  have := count_le_of_hit p hη hh
  omega

end LongTails.Theorems.SeparableLogisticPublicDataGDLowerBound
