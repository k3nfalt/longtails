import LongTails.Setups.HighDimensionalStrongGrowthConfidence
import LongTails.Proofs.HighProbabilityChainFailure
import LongTails.TemplateLowerBound

open MeasureTheory OracleTemplate

namespace LongTails.Proofs.StrongGrowthChain

open LongTails.Setups.StrongGrowthConfidence

lemma chain_valid (q : Params) (hv : LongTails.Setups.HighDimensionalStrongGrowthConfidence.spec.valid q) :
    LongTails.Setups.HighDimensionalAbcNoiseNonconvex.spec.valid q.abc := by
  obtain ⟨hL, hB, hε, -, -, hreg, hd⟩ := hv
  refine ⟨hL, le_rfl, hB, le_rfl, hε, hreg, ?_⟩
  simpa only [Params.abc, zero_mul, zero_div, add_zero] using hd

lemma chain_failure (q : Params) (hv : LongTails.Setups.HighDimensionalStrongGrowthConfidence.spec.valid q)
    (A : Algorithm (EuclideanSpace ℝ (Fin q.d)) (EuclideanSpace ℝ (Fin q.d))
      (EuclideanSpace ℝ (Fin q.d))) (N : ℕ)
    (hN : N ≤ ⌊q.L * q.Δ * (1 + q.B) / (2 ^ 53 * q.ε ^ 2)⌋₊) :
    ∃ f O, spec.admissible q f O ∧
      ¬ spec.successful q f (fun w : A.Seed × ((k : ℕ) → O.Seed k) =>
        execute O A (fun _ => N) w.1 w.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have h := chain_valid q hv
  have hb : N ≤ AbcLowerParameters.lowerBudget q.abc := by
    simpa only [AbcLowerParameters.lowerBudget, Params.abc, zero_mul, zero_div, add_zero] using hN
  obtain ⟨π, hπ⟩ := HighProbabilityChainFailure.exists_hp_failure q.abc h A N hb
  refine ⟨_, _, ⟨ℝ, inferInstance, AbcLowerAssembly.hard_admissible q.abc h π⟩, ?_⟩
  intro hs
  exact hπ ⟨hs.1, le_trans (show 3 / 4 ≤ 1 - q.δ by linarith [hv.2.2.2.2.1]) hs.2⟩

end LongTails.Proofs.StrongGrowthChain
