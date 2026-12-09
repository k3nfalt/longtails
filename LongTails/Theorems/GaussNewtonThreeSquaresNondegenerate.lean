import LongTails.Template
import LongTails.Setups.GaussNewtonNondegenerate
import LongTails.Proofs.GaussNewton.MethodExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonThreeSquaresNondegenerate

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonNondegenerate.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  let q := p.L/p.μ*p.f₀
  let ℓ := Real.logb 2 (1/(p.L/p.μ*p.ε))
  ⌈4*q+Real.logb 2 ℓ+5⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonNondegenerate.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.GaussNewton.method true false p.L p.ε, ?_,
    fun _ _ ↦ GaussNewton.Upper.method_allowed _ _ _ _⟩
  intro p ⟨hL, hμ, he, he'⟩ I O ⟨hs, ho, h₀, hreg⟩
  apply Filter.Eventually.of_forall
  rintro ⟨seed, ξ⟩
  dsimp only
  rw [execution_output]
  let x := GaussNewton.Upper.points true false O seed ξ
  change ‖I.F (x (budget p 0))‖ ≤ p.ε
  have run := GaussNewton.Upper.accepted_execution true false I O ho seed ξ hL hs
  apply (GaussNewton.Upper.solvable_three_run run hμ he he' hs.1 hs.2 (budget p 0)).2 hreg
  apply le_trans _ (Nat.le_ceil _)
  change 4*(p.L/p.μ*‖I.F 0‖)+_+5 ≤ 4*(p.L/p.μ*p.f₀)+_+5
  gcongr

end LongTails.Theorems.GaussNewtonThreeSquaresNondegenerate
