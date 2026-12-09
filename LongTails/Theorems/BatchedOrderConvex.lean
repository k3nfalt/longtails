import LongTails.Template
import LongTails.Setups.BatchedOrderConvex
import LongTails.Proofs.BatchedOrderGuarantee

open scoped Classical

namespace LongTails.Theorems.BatchedOrderConvex

open OracleTemplate LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSearch LongTails.Algorithms.BatchedOrderTuning
open LongTails.Proofs.BatchedOrderGuarantee

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let a := 1 - (p.r : ℝ)
  let A := 2^27 * Real.sqrt p.d * p.G * p.R ≤ p.ε * (p.B : ℝ)^a
  let κ : ℝ := if A then Real.sqrt p.d else 2
  let s := if A then 2*p.d else 2*5^p.d
  let H := ⌈Real.log (16*p.L*p.R/p.ε) / Real.log 2⌉₊
  let K := (p.d+1) * (3*p.d*H+1)
  let k := ⌈Real.log (2048*κ*p.L*p.R/p.ε) / Real.log 2⌉₊
  let M := K * (K+1+s*(s+k))
  let X := max 1 (2^27*κ*p.G*p.R/p.ε)
  let C := if p.G = 0 then 1 else ⌈8192 * X^(max (2 : ℝ) a⁻¹) * Real.log (2*M/p.δ)⌉₊
  if p.L*p.R ≤ p.ε then 0 else M*C

theorem result : Convergence LongTails.Setups.BatchedOrderConvex.spec budget := by
  classical
  have h (p : Params) : ∃ A : Algorithm (Query p) Reply (Ball p),
      spec.valid p → ∀ f O, admissible p f O → spec.successful p f
        (fun seed : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (budget p) seed.1 seed.2)
        (⟨A.law.toMeasure.prod O.law.toMeasure,inferInstance⟩) := by
    by_cases he : p.L*p.R ≤ p.ε
    · have hb : budget p = fun _ => 0 := by
        funext i
        exact ite_eq_left he
      exact ⟨origin p,fun hp f O hf => by rw [hb]; exact origin_success p hp.1 he f O hf⟩
    · by_cases hp : spec.valid p
      · obtain ⟨A,hA⟩ := solve p hp.1 (lt_of_not_ge he) (hp.2.resolve_left he)
        have hb : budget p = fun _ => sampleBudget p := by
          funext i
          exact ite_eq_right he
        exact ⟨A,fun _ f O hf => by rw [hb]; exact hA f O hf⟩
      · exact ⟨origin p,fun hv => (hp hv).elim⟩
  choose A hA using h
  exact ⟨A,hA,fun _ _ => trivial⟩

end LongTails.Theorems.BatchedOrderConvex
