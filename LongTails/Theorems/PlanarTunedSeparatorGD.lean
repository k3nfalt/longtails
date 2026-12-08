import LongTails.Setups.PlanarTunedSeparatorGD
import LongTails.Proofs.PlanarSeparatorBudget

open LongTails.Algorithms.PlanarTunedSeparatorGD LongTails.Proofs.PlanarSeparatorBudget

namespace OracleTemplate.PlanarTunedSeparatorGD

noncomputable def budget : (let S := LongTails.Setups.PlanarTunedSeparatorGD.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ =>
    let r := p.R / p.γ
    ⌊128 * (p.n * r + r^2 * Real.log p.n)⌋₊

theorem result : Convergence LongTails.Setups.PlanarTunedSeparatorGD.spec budget := by
  refine ⟨method, ?_, ?_⟩
  · intro p hp z O hO
    obtain ⟨hd,hn,hg,hR⟩ := hp
    exact Filter.Eventually.of_forall fun ω => tuned_output p hd hn hg hR z O hO ω.1 ω.2
  · intro p hp
    obtain ⟨_,_,hg,_⟩ := hp
    exact ⟨stepSize p, div_pos (by exact_mod_cast p.n.pos) (sq_pos_of_pos hg), rfl⟩

end OracleTemplate.PlanarTunedSeparatorGD
