import LongTails.Algorithms.LogisticTargetLoss
import LongTails.Proofs.SeparableLogisticLowerExecution

open OracleTemplate MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Algorithms.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma upper {row : Regime} (U : Params → ℕ)
    (hit : ∀ p, (spec row).valid p → ∀ D : Instance p,
      0 < stepSize row p ∧ loss D.val ((stoppedStep D.val (stepSize row p))^[U p] 0) ≤ p.ε) :
    Convergence (spec row) (fun p _ => U p) := by
  refine ⟨algorithm row, ?_, ?_⟩
  · intro p hp D O hO
    apply Filter.Eventually.of_forall
    intro ω
    change loss D.val (execute O (gd p (stepSize row p)) _ ω.1 ω.2) ≤ p.ε
    exact (congrArg (loss D.val) (execute_stopped p D _ O hO (U p) ω.1 ω.2)).le.trans
      (hit p hp D).2
  · intro p hp
    obtain ⟨D⟩ := hp.1.1.2.2
    exact ⟨_, (hit p hp D).1, rfl⟩

lemma lower {row : Regime} (D : Params → ℕ)
    (miss : ∀ p, (spec row).valid p → ∀ η : ℝ, 0 < η → ∀ j ≤ D p,
      ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[j] 0)) :
    NonConvergence (spec row) (fun p _ => D p) := by
  rintro p hp _ ⟨η, hη, rfl⟩ b hb
  obtain ⟨I, hI⟩ := miss p hp η hη (b (0 : Fin 1)) (hb (0 : Fin 1))
  exact ⟨I, exactOracle I, fun _ _ _ => rfl, misses I η b hI⟩

end LongTails.Proofs.LogisticTargetLoss
