import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonGlobalNondegeneracy
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.GaussNewtonNondegenerate

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonNondegenerateLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonGlobalNondegeneracy.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌊p.L*p.f₀/(51*p.μ)+5/6⌋₊-1

theorem result : NonConvergence LongTails.Setups.GaussNewtonGlobalNondegeneracy.spec budget := by
  intro p ⟨hL,hμ,hf,hm,hn,_,he⟩ A ha b hb
  obtain ⟨F,J,hd,hl,hnd,hroot,h₀,hard⟩ :=
    GaussNewton.Lower.nondegenerate_lower_bound hL hμ hf hm hn
  let I : Instance (Vec p.n) (Vec p.m) := ⟨F,J⟩
  refine ⟨I, oracle I, ⟨⟨hd,hl⟩, fun _ _ _ ↦ rfl, h₀, hroot, hnd⟩, ?_⟩
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod ((oracle I).law : Measure _)),
    ‖F (execute (oracle I) A b ω.1 ω.2)‖ ≤ p.ε)
  intro hs
  obtain ⟨⟨s,ξ⟩,h⟩ := hs.exists
  exact (not_le_of_gt (he.trans_le (span_obstruction A (oracle I) s ξ I ha b (hb 0)
    hard (fun _ _ _ ↦ rfl)))) h

end LongTails.Theorems.GaussNewtonNondegenerateLowerBound
