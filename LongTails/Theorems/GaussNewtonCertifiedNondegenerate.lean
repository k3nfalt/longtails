import LongTails.Template
import LongTails.Setups.GaussNewtonNondegenerate
import LongTails.Proofs.GaussNewton.InexactOuterExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonCertifiedNondegenerate

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonNondegenerate.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌈4*p.L*p.f₀/((2/3)*p.μ) + 9*max (Real.log ((p.μ/p.L)/p.ε)) 0⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonNondegenerate.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.InexactGaussNewton.method p.L, ?_,
    fun _ _ ↦ GaussNewton.Upper.Inexact.certified_allowed _⟩
  intro p ⟨hL,hμ,he,_⟩ I O ⟨hs,ho,h₀,hreg⟩
  exact Filter.Eventually.of_forall fun ⟨seed,ξ⟩ ↦
    GaussNewton.Upper.Inexact.certified_budget true hL hμ he I O hs ho h₀
      hreg (budget p 0) (Nat.le_ceil _) seed ξ

end LongTails.Theorems.GaussNewtonCertifiedNondegenerate
