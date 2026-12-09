import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LongTails.Algorithms.SeparableLogisticPracticalScale

noncomputable def angular (c : ℝ) := max 0 (1-2/c)

noncomputable def samples (n c ε : ℝ) := min n (max 1 (angular c*Real.log (2/ε))/ε)

noncomputable def scale (n c ε : ℝ) := max 0 (c-2)*(Real.log 2-ε)*samples n c ε

end LongTails.Algorithms.SeparableLogisticPracticalScale
