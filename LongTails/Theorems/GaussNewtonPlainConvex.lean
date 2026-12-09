import LongTails.Template
import LongTails.Setups.GaussNewtonConvexComposite
import LongTails.Proofs.GaussNewton.CompositeBudget

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonPlainConvex

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonConvexComposite.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌈p.L*p.R^2/(2*p.ε)⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonConvexComposite.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.ProxLinear.plain p.L
    (LongTails.Algorithms.ProxLinear.compositeProx p.h), ?_,
    fun _ _ ↦ GaussNewton.ConvexModels.plain_allowed _ _⟩
  intro p ⟨hL,he,hR⟩ I O ⟨hs,ho,⟨hc,hl,hminor⟩,hmin,hd⟩
  have hm := GaussNewton.ConvexModels.compositeModel hc hl I.F I.J hL.le hs.1 hs.2 hminor
  have ct := hl.continuous.comp (continuous_iff_continuousAt.mpr fun y ↦ (hs.1 y).continuousAt)
  apply Filter.Eventually.of_forall
  rintro ⟨seed,ξ⟩
  dsimp only
  rw [execution_output]
  have run := GaussNewton.ConvexModels.plain_trace I O ho hL hc hl seed ξ
  exact GaussNewton.ConvexModels.plain_budget hm hL he hR _ rfl run ct hmin.1 hd

end LongTails.Theorems.GaussNewtonPlainConvex
