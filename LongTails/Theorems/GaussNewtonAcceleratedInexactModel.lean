import LongTails.Template
import LongTails.Setups.InexactConvexModel
import LongTails.Proofs.GaussNewton.InexactModelExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonAcceleratedInexactModel

noncomputable def budget :
    (let S := LongTails.Setups.InexactConvexModel.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  p.N

theorem result : Convergence LongTails.Setups.InexactConvexModel.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.ProxLinear.accelerated p.L
    (fun _ v a r ↦ r v a), ?_, fun _ _ ↦ trivial⟩
  intro p ⟨hL,hδ,hR,hN⟩ I O ho
  exact Filter.Eventually.of_forall fun ⟨seed,ξ⟩ ↦
    GaussNewton.ConvexModels.inexact_execution p hL hδ hR hN I O ho seed ξ

end LongTails.Theorems.GaussNewtonAcceleratedInexactModel
