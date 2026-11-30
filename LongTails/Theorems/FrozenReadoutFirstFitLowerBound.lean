import LongTails.TemplateLowerBound
import LongTails.Setups.BrightnessFrozenReadout
import LongTails.Proofs.FrozenReadoutClassification
import LongTails.Proofs.FrozenReadoutInstances

open OracleTemplate MeasureTheory

namespace LongTails.Theorems.FrozenReadoutFirstFitLowerBound

open LongTails.Setups.BrightnessFrozenReadout
open LongTails.Setups.BrightnessScaledTwoTap (Fitted)
open LongTails.Setups

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊p.R / (Real.log p.R) ^ p.a⌋₊

theorem result : NonConvergence LongTails.Setups.BrightnessFrozenReadout.spec budget := by
  intro p hp A hA b hb
  change Fin 1 → ℕ at b
  change ∀ i : Fin 1, b i ≤ budget p i at hb
  let q := p.X.joint p.s p.R
  let o : Oracle _ _ := { answer := fun _ w _ => BrightnessScaledTwoTap.answer q p.X.x w.2 }
  refine ⟨p.X.x,o,⟨rfl,fun _ _ _ => rfl⟩,?_⟩
  dsimp only
  intro hs
  change ∀ᵐ seed ∂((A.law : Measure A.Seed).prod (o.law : Measure _)),
    Fitted q p.X.x (execute o A b seed.1 seed.2) at hs
  obtain ⟨seed,hfit⟩ := hs.exists
  have hh : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [hh] at hfit
  exact LongTails.Proofs.FrozenLogitExecution.fails p hp A hA o (fun _ _ _ => rfl)
    (b 0) (hb 0) seed.1 seed.2 hfit

end LongTails.Theorems.FrozenReadoutFirstFitLowerBound
