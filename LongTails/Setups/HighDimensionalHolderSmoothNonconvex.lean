import LongTails.Setups.HolderSmoothNonconvex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OracleTemplate

namespace LongTails.Setups.HighDimensionalHolderSmoothNonconvex

open LongTails.Setups.HolderSmoothNonconvex

abbrev spec : Setup := { HolderSmoothNonconvex.spec with
  valid := fun (p : HolderSmoothNonconvex.Params) => HolderSmoothNonconvex.spec.valid p ∧
    (let X := p.Δ * p.H ^ (1 / p.ν) / p.ε ^ ((1 + p.ν) / p.ν)
     let T := ⌊X / (2 ^ (72 / p.ν) * (1 + Real.log (1 + X)) ^ (2 * (1 + p.ν) / p.ν))⌋₊
     1 ≤ T ∧ 2 ^ 70 * ((T : ℝ) + 1) ^ 8 ≤ p.d) }

end LongTails.Setups.HighDimensionalHolderSmoothNonconvex
