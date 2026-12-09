import LongTails.Template
import LongTails.Setups.GaussNewtonSharpComposite
import LongTails.Proofs.GaussNewton.RestartExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonRestartedSharp

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonSharpComposite.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌈(4+2*Real.sqrt 2)*Real.sqrt (p.L*p.Δ/p.γ^2) +
    Real.logb 2 (Real.logb 2 (p.γ^2/(p.L*p.ε)))+1⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonSharpComposite.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.ProxLinear.restarted p.L p.s p.h, ?_,
    fun _ _ ↦ GaussNewton.ConvexModels.restarted_allowed _ _ _⟩
  intro p ⟨hL,hγ,he,hsmall⟩ I O ⟨hs,ho,⟨hc,hl,hminor⟩,hmin,hgap,hsharp⟩
  have hm := GaussNewton.ConvexModels.compositeModel hc hl I.F I.J hL.le hs.1 hs.2 hminor
  have ct := hl.continuous.comp (continuous_iff_continuousAt.mpr fun y ↦ (hs.1 y).continuousAt)
  apply Filter.Eventually.of_forall
  rintro ⟨seed,ξ⟩
  exact GaussNewton.ConvexModels.restart_budget I O ho hL hc hl seed ξ hγ he hsmall hm ct hmin.1
    (fun z ↦ hmin.2 ⟨z,rfl⟩) hsharp hgap (budget p 0) (Nat.le_ceil _)

end LongTails.Theorems.GaussNewtonRestartedSharp
