import LongTails.Template
import LongTails.Setups.GaussNewtonResidualFloor
import LongTails.Proofs.GaussNewton.MethodExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonPositiveFloor

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonResidualFloor.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌈36*p.L*(p.f₀-p.c)/p.μ + (18+32*p.L*p.c/p.μ)*max (Real.log (max p.c (p.μ/p.L)/p.ε)) 0⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonResidualFloor.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.GaussNewton.method p.three false p.L p.ε, ?_,
    fun _ _ ↦ GaussNewton.Upper.method_allowed _ _ _ _⟩
  intro p ⟨hL,hμ,he,hc⟩ I O ⟨hs,ho,h₀,hfloor,hpl⟩
  apply Filter.Eventually.of_forall
  rintro ⟨seed, ξ⟩
  dsimp only
  rw [execution_output]
  let x := GaussNewton.Upper.points p.three false O seed ξ
  change ‖I.F (x (budget p 0))‖-p.c ≤ p.ε
  have run := GaussNewton.Upper.accepted_execution p.three false I O ho seed ξ hL hs
  apply (GaussNewton.Upper.floor_run run hμ hc he hfloor hs.1 hs.2 hpl (budget p 0)).2
  apply le_trans _ (Nat.le_ceil _)
  change 36*p.L*(‖I.F 0‖-p.c)/p.μ+_ ≤ 36*p.L*(p.f₀-p.c)/p.μ+_
  gcongr

end LongTails.Theorems.GaussNewtonPositiveFloor
