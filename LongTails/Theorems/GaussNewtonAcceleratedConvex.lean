import LongTails.Template
import LongTails.Setups.GaussNewtonConvexComposite
import LongTails.Proofs.GaussNewton.CompositeBudget

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonAcceleratedConvex

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonConvexComposite.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌈Real.sqrt (2*p.L*p.R^2/p.ε)⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonConvexComposite.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.ProxLinear.accelerated p.L
    (LongTails.Algorithms.ProxLinear.compositeProx p.h), ?_,
    fun _ _ ↦ GaussNewton.ConvexModels.accelerated_allowed _ _⟩
  intro p ⟨hL,he,hR⟩ I O ⟨hs,ho,⟨hc,hl,hminor⟩,hmin,hd⟩
  have hm := GaussNewton.ConvexModels.compositeModel hc hl I.F I.J hL.le hs.1 hs.2 hminor
  have ct := hl.continuous.comp (continuous_iff_continuousAt.mpr fun y ↦ (hs.1 y).continuousAt)
  apply Filter.Eventually.of_forall
  rintro ⟨seed,ξ⟩
  dsimp only
  rw [execution_output]
  have run := GaussNewton.ConvexModels.accelerated_trace I O ho hL hc hl seed ξ
  exact GaussNewton.ConvexModels.accelerated_budget hm hL he hR rfl run ct hmin.1 hd

end LongTails.Theorems.GaussNewtonAcceleratedConvex
