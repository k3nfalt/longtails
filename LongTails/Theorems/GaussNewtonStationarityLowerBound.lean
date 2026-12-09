import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonStationaryMeasures
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.StationaryObstruction

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonStationarityLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonStationaryMeasures.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌊p.L*p.Δ/(816*p.ε^2)+1/2⌋₊-1

theorem result : NonConvergence LongTails.Setups.GaussNewtonStationaryMeasures.spec budget := by
  intro p ⟨hL,he,hΔ,hc,hm,hn⟩ A ha b hb
  obtain ⟨F,J,hd,hl,hfloor,h₀,hard⟩ :=
    GaussNewton.Lower.stationarity_lower_bound hL he hΔ hc hm hn
  let I : Instance (Vec p.n) (Vec p.m) := ⟨F,J⟩
  refine ⟨I, oracle I, ⟨⟨hd,hl⟩, fun _ _ _ ↦ rfl, hfloor, h₀⟩, ?_⟩
  let success := fun x ↦ ‖gradient (fun y ↦ ‖F y‖) x‖ ≤ p.ε ∨
    ∃ three v, IsMinOn (localModel three (F x) (J x) p.L) Set.univ v ∧ p.L*‖v‖ ≤ p.ε
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod ((oracle I).law : Measure _)),
    success (execute (oracle I) A b ω.1 ω.2))
  intro hs
  obtain ⟨⟨s,ξ⟩,hit⟩ := hs.exists
  apply (span_obstruction A (oracle I) s ξ I ha b (hb 0) (P := fun x ↦ ¬ success x)
    _ (fun _ _ _ ↦ rfl)) hit
  intro q hq x hx
  obtain ⟨hg,hstep⟩ := hard q hq x hx
  rintro (small | small)
  · linarith
  · exact GaussNewton.Lower.stationary_obstruction hL he hstep small

end LongTails.Theorems.GaussNewtonStationarityLowerBound
