import LongTails.Algorithms.LogisticTargetLoss
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Proofs.SeparableLogisticPaddedBounds

open OracleTemplate MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma instance_exists {p : Params} (hp : spec.valid p) : Nonempty (Instance p) := by
  obtain ⟨hn, _, _, _, hg, hR⟩ := hp
  exact SeparableLogisticPaddedBounds.inhabited p (by omega) hg hR

lemma upper (U : Params → ℕ) (η : Params → ℝ)
    (hit : ∀ p, spec.valid p → ∀ D : Instance p,
      0 < η p ∧ loss D.val ((stoppedStep D.val (η p))^[U p] 0) ≤ p.ε) :
    Convergence spec (fun p _ => U p) := by
  refine ⟨fun p => gd p (η p), ?_, ?_⟩
  · intro p hp D O hO
    apply Filter.Eventually.of_forall
    intro ω
    change loss D.val (execute O (gd p (η p)) _ ω.1 ω.2) ≤ p.ε
    exact (congrArg (loss D.val) (execute_stopped p D _ O hO (U p) ω.1 ω.2)).le.trans
      (hit p hp D).2
  · intro p hp
    obtain ⟨D⟩ := instance_exists hp
    exact ⟨_, (hit p hp D).1, rfl⟩

lemma lower (D : Params → NatWithMinusOne)
    (miss : ∀ p, spec.valid p → ∀ η : ℝ, 0 < η → ∀ j : ℕ, (j : NatWithMinusOne) ≤ D p →
      ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[j] 0)) :
    NonConvergence spec (fun p _ => D p) := by
  rintro p hp _ ⟨η, hη, rfl⟩ b hb
  obtain ⟨I, hI⟩ := miss p hp η hη (b (0 : Fin 1)) (hb (0 : Fin 1))
  exact ⟨I, exactOracle I, fun _ _ _ => rfl, misses I η b hI⟩

end LongTails.Proofs.LogisticTargetLoss
