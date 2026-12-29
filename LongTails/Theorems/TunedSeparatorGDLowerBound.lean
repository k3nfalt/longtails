import LongTails.TemplateLowerBound
import LongTails.Setups.TunedSeparatorGD
import LongTails.Proofs.TunedSeparatorWitness

open LongTails.Setups.TunedSeparatorGD
open LongTails.Proofs.TunedSeparatorWitness

namespace OracleTemplate.TunedSeparatorGDLowerBound

noncomputable def budget : (let S := LongTails.Setups.TunedSeparatorGD.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊p.n * (p.R / p.γ) ^ 2 / 2 ^ 21⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.TunedSeparatorGD.spec budget := by
  intro p hp A hA b hb
  simp only [budget, Nat.lt_succ_iff] at hb
  obtain ⟨hd, hn, hγ, hR⟩ := hp
  obtain ⟨η, w₀, hη, hw, rfl⟩ := hA
  obtain ⟨D,hD⟩ := hard_instance p hd hn hγ hR w₀ hw
  refine ⟨D, exactOracle D.val, fun _ _ _ => rfl, fails_execution D η w₀ b (hD η hη _ ?_)⟩
  have H : b (0 : Fin 1) ≤ ⌊p.n * (p.R / p.γ) ^ 2 / 2 ^ 21⌋₊ := hb (0 : Fin 1)
  have h := (Nat.cast_le.mpr H : (b (0 : Fin 1) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  refine h.trans ?_
  calc
    _ = (p.n : ℝ) * (p.R / p.γ) ^ 2 * (1/2097152) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

end OracleTemplate.TunedSeparatorGDLowerBound
