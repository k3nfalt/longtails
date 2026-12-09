import LongTails.Template
import LongTails.Setups.GaussNewtonStationarity
import LongTails.Proofs.GaussNewton.MethodExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonStationaryStep

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonStationarity.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  max 1 ⌈2*p.L*p.Δ/p.ε^2⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonStationarity.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.GaussNewton.method p.three true p.L p.ε, ?_,
    fun _ _ ↦ GaussNewton.Upper.method_allowed _ _ _ _⟩
  intro p ⟨hL,he⟩ I O ⟨hs,ho,hgap,hfloor⟩
  exact Filter.Eventually.of_forall fun ⟨seed, ξ⟩ ↦
    GaussNewton.Upper.certificate_execution p.three I O ho hL he hs hgap hfloor seed ξ

end LongTails.Theorems.GaussNewtonStationaryStep
