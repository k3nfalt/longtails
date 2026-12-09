import LongTails.Setups.TunedSeparatorGD

open OracleTemplate
open LongTails.Setups.TunedSeparatorGD

namespace LongTails.Setups.PlanarTunedSeparatorGD

noncomputable def spec : Setup := { TunedSeparatorGD.spec with
  valid := fun p => (p.d : ℕ) = 2 ∧ 128 ≤ (p.n : ℕ) ∧ 0 < p.γ ∧ 8 * p.γ ≤ p.R }

end LongTails.Setups.PlanarTunedSeparatorGD
