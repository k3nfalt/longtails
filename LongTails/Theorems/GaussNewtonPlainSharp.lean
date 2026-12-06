import LongTails.Template
import LongTails.Setups.GaussNewtonSharpComposite
import LongTails.Proofs.GaussNewton.CompositeExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonPlainSharp

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonSharpComposite.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌈2*p.L*p.Δ/p.γ^2 + Real.logb 2 (Real.logb 2 (p.γ^2/(p.L*p.ε)))+2⌉₊

theorem result : Convergence LongTails.Setups.GaussNewtonSharpComposite.spec budget := by
  refine ⟨fun p ↦ LongTails.Algorithms.ProxLinear.plain p.L
    (LongTails.Algorithms.ProxLinear.compositeProx p.h), ?_,
    fun _ _ ↦ GaussNewton.ConvexModels.plain_allowed _ _⟩
  intro p ⟨hL,hγ,he,hsmall⟩ I O ⟨hs,ho,⟨hc,hl,hminor⟩,hmin,hgap,hsharp⟩
  have hm := GaussNewton.ConvexModels.compositeModel hc hl I.F I.J hL.le hs.1 hs.2 hminor
  have ct := hl.continuous.comp (continuous_iff_continuousAt.mpr fun y ↦ (hs.1 y).continuousAt)
  have cv := GaussNewton.ConvexModels.convex_of_touching_minorants hm.convex hminor
    (fun x ↦ by simp [GaussNewton.ConvexModels.linearModel])
  apply Filter.Eventually.of_forall
  rintro ⟨seed,ξ⟩
  dsimp only
  rw [execution_output]
  have run := GaussNewton.ConvexModels.plain_trace I O ho hL hc hl seed ξ
  apply GaussNewton.ConvexModels.plain_sharp_complexity hm hL hγ he hsmall cv ct hmin.1
    (fun x ↦ hmin.2 ⟨x,rfl⟩) _ run hsharp (budget p 0)
  apply le_trans _ (Nat.le_ceil _)
  change 2*p.L*(p.h (I.F 0)-p.s)/p.γ^2+_+2 ≤ 2*p.L*p.Δ/p.γ^2+_+2
  gcongr

end LongTails.Theorems.GaussNewtonPlainSharp
