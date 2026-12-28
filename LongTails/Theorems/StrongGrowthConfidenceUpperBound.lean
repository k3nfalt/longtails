import LongTails.Setups.StrongGrowthConfidence
import LongTails.Proofs.StrongGrowthUpper

namespace LongTails.Theorems.StrongGrowthConfidenceUpperBound

open MeasureTheory OracleTemplate LongTails.Setups.StrongGrowthConfidence
open LongTails.Algorithms.StrongGrowthConfidence
open LongTails.Proofs StrongGrowthExecution HighProbabilityExecution

noncomputable def budget :
    (let S := LongTails.Setups.StrongGrowthConfidence.spec
     S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let T := q.L * q.Δ / q.ε ^ 2
  ⌈2 ^ 88 * ((1 + q.B) * T + Real.sqrt T * Real.log (16 / q.δ) / Real.log (1 + 1 / q.B))⌉₊

theorem result : Convergence LongTails.Setups.StrongGrowthConfidence.spec budget := by
  refine ⟨algorithm, fun q hv f O hadm => ?_, fun _ _ => trivial⟩
  dsimp only [spec, LongTails.Setups.AbcNoiseNonconvex.spec, Params.model, Params.abc,
    LongTails.Setups.HighDimensionalAbcNoiseNonconvex.toGeneral] at hadm
  obtain ⟨Ω, m, g, p, P, fstar, hiid, rfl, hf, hlip, hlow, -, hgap, hg, hgi, hmean,
    hvi, hvar⟩ := hadm
  let : MeasurableSpace (EuclideanSpace ℝ (Fin q.d)) := (Params.model q Ω).measurableE
  let : BorelSpace (EuclideanSpace ℝ (Fin q.d)) := (Params.model q Ω).borelE
  simp only [mul_zero, zero_mul, zero_add, add_zero] at hvar
  have hs := StrongGrowthUpper.success hv q.x0 hiid hf hlip hlow hgap hg hgi hmean hvi hvar
  intro A R
  let s := schedule q
  have he : R = fun u : s.Seed × (ℕ → Ω) =>
      exam s g (pool s g q.x0 (blocks s.train u.2) u.1) (tail s u.2) := by
    funext u
    exact (QueryPlan.execute_sampledPlan_of_le s.law P q.x0 q.x0 s.cost _ (plan s q.x0) g u.1 u.2
      (StrongGrowthBudget.cost_bound hv)).trans (plan_eval s g q.x0 u.2 u.1)
  rw [he]
  exact hs

end LongTails.Theorems.StrongGrowthConfidenceUpperBound
