import LongTails.Algorithms.LogisticTargetLoss
import LongTails.Proofs.SeparableLogisticLowerExecution

open OracleTemplate MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Algorithms.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma regime_mem (p : Params) : inRegime (regime p) p := by
  unfold regime
  dsimp only
  split_ifs <;> simp_all [inRegime, lt_min_iff]
  grind

lemma regime_eq {row : Regime} {p : Params} (h : inRegime row p) : regime p = row := by
  cases row <;> simp only [inRegime, lt_min_iff, max_le_iff] at h <;>
    unfold regime <;> dsimp only <;> split_ifs <;> first | rfl | grind

lemma table_cases {α : Type*} (p : Params) (low rank middle cubic large fewRank fewSamples fewLarge : α) :
    let n : ℝ := p.n
    let κ := (p.R / p.γ)^2
    let H := 1 / Real.sqrt p.ε
    let L := Real.log H
    let G := 2^91 * L
    (if H ≤ n then low
     else if G ≤ n then
       if κ < G then rank
       else if κ < min (L^3) H then middle
       else if κ < H then cubic else large
     else if κ ≤ n then fewRank
     else if κ < H then fewSamples else fewLarge) =
      match regime p with
      | .low => low
      | .rank => rank
      | .middle => middle
      | .cubic => cubic
      | .large => large
      | .fewRank => fewRank
      | .fewSamples => fewSamples
      | .fewLarge => fewLarge := by
  unfold regime threshold
  dsimp only
  split_ifs <;> rfl

lemma row_valid {p : Params} (hp : spec.valid p) : (rowSpec (regime p)).valid p :=
  ⟨hp.1, hp.2.1, hp.2.2, regime_mem p⟩

lemma upper (U : Params → ℕ)
    (hit : ∀ row p, (rowSpec row).valid p → ∀ D : Instance p,
      0 < stepSize row p ∧ loss D.val ((stoppedStep D.val (stepSize row p))^[U p] 0) ≤ p.ε) :
    Convergence spec (fun p _ => U p) := by
  refine ⟨fun p => algorithm (regime p) p, ?_, ?_⟩
  · intro p hp D O hO
    apply Filter.Eventually.of_forall
    intro ω
    change loss D.val (execute O (gd p (stepSize (regime p) p)) _ ω.1 ω.2) ≤ p.ε
    exact (congrArg (loss D.val) (execute_stopped p D _ O hO (U p) ω.1 ω.2)).le.trans
      (hit _ p (row_valid hp) D).2
  · intro p hp
    obtain ⟨D⟩ := hp.1.1.2.2
    exact ⟨_, (hit _ p (row_valid hp) D).1, rfl⟩

lemma lower (D : Params → ℕ)
    (miss : ∀ row p, (rowSpec row).valid p → ∀ η : ℝ, 0 < η → ∀ j ≤ D p,
      ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[j] 0)) :
    NonConvergence spec (fun p _ => D p) := by
  rintro p hp _ ⟨η, hη, rfl⟩ b hb
  obtain ⟨I, hI⟩ := miss _ p (row_valid hp) η hη (b (0 : Fin 1)) (hb (0 : Fin 1))
  exact ⟨I, exactOracle I, fun _ _ _ => rfl, misses I η b hI⟩

end LongTails.Proofs.LogisticTargetLoss
