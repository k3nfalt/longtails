import LongTails.Setups.TunedSeparatorGD

namespace LongTails.Algorithms.TunedSeparatorGD

open LongTails.Setups.TunedSeparatorGD

noncomputable def method (p : Params) := gd p (8 * Real.log (2 * Real.exp 1 * p.n) / p.R ^ 2) 0

end LongTails.Algorithms.TunedSeparatorGD
