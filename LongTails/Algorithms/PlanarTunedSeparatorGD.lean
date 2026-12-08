import LongTails.Setups.PlanarTunedSeparatorGD

open LongTails.Setups.TunedSeparatorGD

namespace LongTails.Algorithms.PlanarTunedSeparatorGD

noncomputable def stepSize (p : Params) : ℝ := p.n / p.γ ^ 2

noncomputable def method (p : Params) := gd p (stepSize p)

end LongTails.Algorithms.PlanarTunedSeparatorGD
