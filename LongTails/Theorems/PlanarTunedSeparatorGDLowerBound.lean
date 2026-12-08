import LongTails.TemplateLowerBound
import LongTails.Setups.PlanarTunedSeparatorGD
import LongTails.Proofs.PlanarSeparatorWitness

open LongTails.Proofs.PlanarSeparatorWitness LongTails.Proofs.PlanarSeparatorTwoCluster

namespace OracleTemplate.PlanarTunedSeparatorGDLowerBound

noncomputable def budget : (let S := LongTails.Setups.PlanarTunedSeparatorGD.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ =>
    let r := p.R / p.γ
    ⌊max (p.n*r/8) (r^2/1024)⌋₊

theorem result : NonConvergence LongTails.Setups.PlanarTunedSeparatorGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨hd,hn,hg,hR⟩ := hp
  obtain ⟨η,hη,rfl⟩ := hA
  have H : b (0 : Fin 1) ≤ ⌊max (p.n*(p.R/p.γ)/8) ((p.R/p.γ)^2/1024)⌋₊ := hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := hard_instance p hd hn hg hR η hη (b (0 : Fin 1))
    ((Nat.cast_le.mpr H).trans (Nat.floor_le (le_max_of_le_right (by positivity))))
  exact ⟨D,detOracle D.val,fun _ _ _ => rfl,fails_of_iterate D b hD⟩

end OracleTemplate.PlanarTunedSeparatorGDLowerBound
