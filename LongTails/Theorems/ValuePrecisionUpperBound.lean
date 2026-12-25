import LongTails.Setups.ValuePrecisionStationarity
import LongTails.Proofs.PrecisionExecution

open MeasureTheory OracleTemplate
open LongTails.Setups.ValuePrecisionStationarity LongTails.Algorithms.PrecisionDescent

namespace LongTails.Theorems.ValuePrecisionUpperBound

noncomputable def budget : (let S := LongTails.Setups.ValuePrecisionStationarity.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌈16384 * (1 + p.L * p.Δ / p.ε ^ 2 + p.k * (1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε))⌉₊

theorem result : Convergence LongTails.Setups.ValuePrecisionStationarity.spec budget := by
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  intro p hp f O ho
  have h : ∀ z : (algorithm p).Seed × ((j : ℕ) → O.Seed j),
      ‖gradient f (execute O (algorithm p) (budget p) z.1 z.2)‖ ≤ p.ε := by
    rintro ⟨⟨⟩, ξ⟩
    exact LongTails.Proofs.PrecisionLedger.execution_accuracy p f O hp ho _ (Nat.le_ceil _) ξ
  have hempty : {z | p.ε < ‖gradient f (execute O (algorithm p) (budget p) z.1 z.2)‖} =
      (∅ : Set ((algorithm p).Seed × ((j : ℕ) → O.Seed j))) :=
    Set.eq_empty_iff_forall_notMem.mpr (fun z => not_lt_of_ge (h z))
  simp only [spec, LongTails.Setups.CorruptedFirstOrderNonconvex.spec, hempty, measure_empty, zero_le]

end LongTails.Theorems.ValuePrecisionUpperBound
