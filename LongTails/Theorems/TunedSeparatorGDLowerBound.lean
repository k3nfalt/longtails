import LongTails.TemplateLowerBound
import LongTails.Setups.TunedSeparatorGD
import LongTails.Proofs.TunedSeparatorWitness

open LongTails.Setups.TunedSeparatorGD
open LongTails.Proofs.TunedSeparatorWitness

namespace OracleTemplate.TunedSeparatorGDLowerBound

noncomputable def budget : (let S := LongTails.Setups.TunedSeparatorGD.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊p.n * (p.R / p.γ) ^ 2 / 2 ^ 21⌋₊

theorem result : NonConvergence LongTails.Setups.TunedSeparatorGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨hd, hn, hγ, hR⟩ := hp
  obtain ⟨D,hD⟩ := hard_instance p hd hn hγ hR
  obtain ⟨η,hη,rfl⟩ := hA
  refine ⟨D, exactOracle D.val, fun _ _ _ => rfl, fails_execution D η b (hD η hη _ ?_)⟩
  have H : b (0 : Fin 1) ≤ ⌊p.n * (p.R / p.γ) ^ 2 / 2 ^ 21⌋₊ := hb (0 : Fin 1)
  have h := (Nat.cast_le.mpr H : (b (0 : Fin 1) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  exact h.trans_eq (by norm_num)

end OracleTemplate.TunedSeparatorGDLowerBound
