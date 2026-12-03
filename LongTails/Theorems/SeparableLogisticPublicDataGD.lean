import LongTails.Setups.SeparableLogisticLossGDPublicData
import LongTails.Proofs.SeparableLogisticPublicSelection
import LongTails.Proofs.SeparableLogisticPublicMesh
import LongTails.Proofs.SeparableLogisticPublicExecution

open MeasureTheory OracleTemplate Set
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicSelection
open LongTails.Proofs.SeparableLogisticPublicExecution

namespace LongTails.Theorems.SeparableLogisticPublicDataGD

abbrev Naturals := ℕ

def uncertifiedSteps (p : Params) (k : ℕ) : Set ℝ := (excluded p k)ᶜ

noncomputable def budget : (let S := LongTails.Setups.SeparableLogisticLossGDPublicData.spec
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⨅ k : {k : Naturals // ∃ η : ℝ, 0 < η ∧ η ∈ uncertifiedSteps p k}, k.val

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGDPublicData.spec budget := by
  refine ⟨algorithm,?_,?_⟩
  · intro p hp I O hO
    obtain ⟨_,hh⟩ := selected p hp
    apply Filter.Eventually.of_forall
    intro s
    have he := congrArg (fun k : ℕ => loss p (execute O (gd p (rate p)) (fun _ => k) s.1 s.2))
      (count_as_inf p)
    apply he.le.trans
    exact (congrArg (loss p) (execute_stopped p (rate p) O hO (count p) s.1 s.2)).le.trans
      ((stopped_iff p (rate p) _ 0).mpr hh)
  · exact fun p hp => ⟨rate p,(selected p hp).1,rfl⟩

end LongTails.Theorems.SeparableLogisticPublicDataGD
