import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonScalarFloor
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.YueLower

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonLogarithmicFloorLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonScalarFloor.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  p.k

theorem result : NonConvergence LongTails.Setups.GaussNewtonScalarFloor.spec budget := by
  intro p ⟨hL,hμ,hc,hΔ,he,hcond,hk,hbnd⟩ A ha b hb
  obtain ⟨F,J,hd,hl,hfloor,h₀,hpl,hard⟩ :=
    GaussNewton.Lower.Geometric.floor_log_lower hL hμ hc hΔ he hcond p.k hk hbnd
  let I : Instance (Vec (p.k+p.k)) ℝ := ⟨F,J⟩
  refine ⟨I, oracle I, ⟨⟨hd,hl⟩, fun _ _ _ ↦ rfl, hfloor, h₀, hpl⟩, ?_⟩
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod ((oracle I).law : Measure _)),
    |F (execute (oracle I) A b ω.1 ω.2)|-p.c ≤ p.ε)
  intro hs
  obtain ⟨⟨s,ξ⟩,h⟩ := hs.exists
  exact (not_le_of_gt (span_obstruction A (oracle I) s ξ I ha b (hb 0)
    (P := fun x ↦ p.ε < |F x|-p.c) hard (fun _ _ _ ↦ rfl))) h

end LongTails.Theorems.GaussNewtonLogarithmicFloorLowerBound
