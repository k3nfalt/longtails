import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonSharpInequality
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.ConvexQuadratic

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonSharpConvexLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonSharpInequality.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌊Real.sqrt (p.L*p.Δ/(6*p.γ^2))⌋₊

theorem result : NonConvergence LongTails.Setups.GaussNewtonSharpInequality.spec budget := by
  intro p ⟨hL,hγ,hΔ,hsize,hn⟩ A ha b hb
  obtain ⟨d,w,δ,_,_,hd,hl,hlin,_,hw,h₀,hsharp,hard⟩ :=
    GaussNewton.Chebyshev.sharp_lower_bound hL hγ hΔ hsize p.n hn
  let F := fun x ↦ GaussNewton.Chebyshev.quad d w x - δ
  let g := GaussNewton.Chebyshev.grad d w
  let I : Instance (Vec p.n) ℝ := ⟨F, fun x ↦ innerSL ℝ (g x)⟩
  have lip (x y) : ‖I.J x-I.J y‖ ≤ p.L*‖x-y‖ := by
    change ‖innerSL ℝ (g x) - innerSL ℝ (g y)‖ ≤ _
    simpa only [← map_sub, innerSL_apply_norm] using hl x y
  refine ⟨I, oracle I, ⟨⟨hd,lip⟩, fun _ _ _ ↦ rfl, hlin, ⟨w,hw⟩, h₀, hsharp⟩, ?_⟩
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod ((oracle I).law : Measure _)),
    max (F (execute (oracle I) A b ω.1 ω.2)) 0 ≤ p.Δ/7)
  intro hs
  obtain ⟨⟨s,ξ⟩,hit⟩ := hs.exists
  have h := span_obstruction A (oracle I) s ξ I ha b (hb 0)
    (P := fun x ↦ 11/75*p.Δ ≤ max (F x) 0) (by
      intro q hq v hv
      have rows : (fun i ↦ ⇑(I.J (q i)).adjoint) = fun i (u : ℝ) ↦ u • g (q i) := by
        funext i u
        simp [I, ContinuousLinearMap.adjoint_innerSL_apply]
      rw [rows] at hq hv
      exact hard q hq v hv) (fun _ _ _ ↦ rfl)
  linarith

end LongTails.Theorems.GaussNewtonSharpConvexLowerBound
