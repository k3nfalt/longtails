import LongTails.TemplateLowerBound
import LongTails.Setups.UndampedGaussNewtonCycleHardness
import LongTails.Proofs.UndampedGaussNewtonCycle

open MeasureTheory

namespace LongTails.Theorems.UndampedGaussNewtonCycleLowerBound

open OracleTemplate LongTails.Setups.UndampedGaussNewtonCycle
open LongTails.Proofs.UndampedGaussNewtonCycle

noncomputable def budget :
    (let S := LongTails.Setups.UndampedGaussNewtonCycleHardness.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  p.K

theorem result : NonConvergence LongTails.Setups.UndampedGaussNewtonCycleHardness.spec budget := by
  intro p hp A hA b _
  have hb : b = fun _ ↦ b 0 := funext fun i ↦ congrArg b (Subsingleton.elim i 0)
  rw [hb]
  refine ⟨hardInstance, hardOracle, hard_admissible p.ε, ?_⟩
  change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod (hardOracle.law : Measure _)),
    |hardInstance.residual (execute hardOracle A (fun _ ↦ b 0) ω.1 ω.2)| ≤ p.ε)
  intro hs
  obtain ⟨ω, hω⟩ := hs.exists
  rw [execution_residual A hA (b 0) ω.1 ω.2] at hω
  exact (not_le_of_gt hp.2) hω

end LongTails.Theorems.UndampedGaussNewtonCycleLowerBound
