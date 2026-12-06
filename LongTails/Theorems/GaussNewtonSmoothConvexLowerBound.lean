import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonSmoothConvex
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.ConvexSmoothLower

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonSmoothConvexLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonSmoothConvex.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  p.k

theorem result : NonConvergence LongTails.Setups.GaussNewtonSmoothConvex.spec budget := by
  intro p ⟨hL,hn⟩ A ha b hb
  obtain ⟨F,g,z,hc,hd,hl,hz,hmin,hard⟩ := GaussNewton.SmoothLower.smooth_lower_bound hn hL
  let I : Instance (Vec p.n) ℝ := ⟨F,fun x ↦ innerSL ℝ (g x)⟩
  have lip (x y) : ‖I.J x - I.J y‖ ≤ p.L*‖x-y‖ := by
    change ‖innerSL ℝ (g x) - innerSL ℝ (g y)‖ ≤ _
    simpa only [← map_sub, innerSL_apply_norm] using hl x y
  refine ⟨I, oracle I, ⟨⟨hd,lip⟩, fun _ _ _ ↦ rfl, hc, z, hmin⟩, ?_⟩
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod ((oracle I).law : Measure _)),
    ∀ w, 0 < ‖w‖ → (∀ x, F w ≤ F x) →
      F (execute (oracle I) A b ω.1 ω.2)-F w < 3*p.L*‖w‖^2/(32*((p.k:ℝ)+1)^2))
  intro hs
  obtain ⟨⟨s,ξ⟩,hit⟩ := hs.exists
  apply (not_lt_of_ge ?_) (hit z hz hmin)
  apply span_obstruction A (oracle I) s ξ I ha b (hb 0) (P := fun x ↦
    3*p.L*‖z‖^2/(32*((p.k:ℝ)+1)^2) ≤ F x-F z) _ (fun _ _ _ ↦ rfl)
  intro q hq v hv
  have rows : (fun i ↦ ⇑(I.J (q i)).adjoint) = fun i (u : ℝ) ↦ u • g (q i) := by
    funext i u
    simp [I, ContinuousLinearMap.adjoint_innerSL_apply]
  rw [rows] at hq hv
  exact hard q hq v hv

end LongTails.Theorems.GaussNewtonSmoothConvexLowerBound
