import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonPrescribedFloor
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.LowerFloor

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonPositiveFloorLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonPrescribedFloor.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌊p.L*Real.sqrt (p.f₀^2-p.c^2)/(51*p.μ)+5/6⌋₊-1

theorem result : NonConvergence LongTails.Setups.GaussNewtonPrescribedFloor.spec budget := by
  intro p ⟨hL,hμ,hc,hf,hgap,_,he⟩ A ha b hb
  obtain ⟨F,J,hd,hl,hpl,hfloor,h₀,hard⟩ :=
    GaussNewton.Lower.floor_lower_bound hL hμ hc hf hgap
  let I : Instance (Vec p.dimension) (Vec 2) := ⟨F,J⟩
  refine ⟨I, oracle I, ⟨⟨hd,hl⟩, fun _ _ _ ↦ rfl, hfloor, h₀, hpl⟩, ?_⟩
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod ((oracle I).law : Measure _)),
    ‖F (execute (oracle I) A b ω.1 ω.2)‖-p.c ≤ p.ε)
  intro hs
  obtain ⟨⟨s,ξ⟩,h⟩ := hs.exists
  exact (not_le_of_gt (he.trans_le (span_obstruction A (oracle I) s ξ I ha b (hb 0)
    hard (fun _ _ _ ↦ rfl)))) h

end LongTails.Theorems.GaussNewtonPositiveFloorLowerBound
