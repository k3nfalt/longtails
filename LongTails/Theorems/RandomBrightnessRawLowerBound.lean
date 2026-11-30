import LongTails.Setups.BrightnessRotationRaw
import LongTails.Proofs.BrightnessRandomSeparation
import LongTails.TemplateLowerBound

open OracleTemplate MeasureTheory
open LongTails.Setups.BrightnessRotationRaw

namespace LongTails.Theorems.RandomBrightnessRawLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.BrightnessRotationRaw.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊p.R / (Real.log p.R)^p.a⌋₊

theorem result : NonConvergence LongTails.Setups.BrightnessRotationRaw.spec budget := by
  intro p hp A hA b hb
  change Fin 1 → ℕ at b
  change ∀ i : Fin 1, b i ≤ budget p i at hb
  let r := p.raw
  obtain ⟨_,_,_,hr,hfast,hslow⟩ := hp
  let o : Oracle _ _ := { answer := fun _ q _ => answer r.rows q.2 }
  refine ⟨r.rows,o,⟨rfl,fun _ _ _ => rfl⟩,?_⟩
  dsimp only
  intro hs
  change ∀ᵐ seed ∂((A.law : Measure A.Seed).prod (o.law : Measure _)),
    fits r.rows (execute o A b seed.1 seed.2) at hs
  obtain ⟨seed,hfit⟩ := hs.exists
  have hwin : b 0 ≤ r.window := hb 0
  have hT := (LongTails.Proofs.BrightnessRotationRawDynamics.scale_prices r hr
    (le_refl (r.threshold*Real.log r.R))).1
  have hf := LongTails.Proofs.BrightnessRotationRawExecution.execute_fails r hr A hA (b 0) hwin
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwin) (sq_nonneg _)).trans hfast)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwin) hT.le)
      (sq_nonneg _)).trans hslow) seed.1
  have hh : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  change fits r.rows (execute o A b seed.1 seed.2) at hfit
  rw [hh] at hfit
  exact hf hfit

end LongTails.Theorems.RandomBrightnessRawLowerBound
