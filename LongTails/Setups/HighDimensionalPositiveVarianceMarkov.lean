import LongTails.Setups.PositiveVarianceMarkov

namespace LongTails.Setups.HighDimensionalPositiveVarianceMarkov

open MarkovSmoothNonconvex (Params)

noncomputable def depth (p : Params) : ℕ := ⌊p.L * p.Δ / (11059200 * p.ε ^ 2)⌋₊ - 1

noncomputable def horizon (p : Params) : ℕ := ⌊p.τ * p.L * p.Δ / (2 ^ 32 * p.ε ^ 2)⌋₊

noncomputable def precision (p : Params) : ℝ :=
  p.σ / (120 * p.ε * (16 * (horizon p + 1 : ℕ) : ℕ))

noncomputable def draws (p : Params) : ℕ :=
  let K := (depth p : ℝ) + 1
  ⌈K * (256 * (4096*K)^2) * (32*K)^2 / precision p ^ 2⌉₊ + 1

noncomputable def width (p : Params) : ℕ :=
  let K := (depth p : ℝ) + 1
  let B := 4096*K
  let u := max (16*B) (4*K*(32*K + 1024*B) / precision p)
  ⌈(draws p * 2 * u)^2⌉₊ + 1

noncomputable def labels (p : Params) : ℕ :=
  let K := (depth p : ℝ) + 1
  let M := (width p : ℝ)
  ⌈2048 * (horizon p + 1 : ℝ) * K * M^2 * (4096*K)^2⌉₊ + 1

def Valid (p : Params) : Prop :=
  PositiveVarianceMarkov.Valid p ∧ 2^26 * p.ε^2 ≤ p.L*p.Δ ∧
    if 4096*p.ε ≤ p.σ then
      2^40 * (1 + p.τ*p.L*p.Δ*p.σ^2/p.ε^4)^4 ≤ (p.d : ℝ)
    else
      (depth p + 1) * (1 + width p * labels p) ≤ p.d

abbrev spec : OracleTemplate.Setup := { PositiveVarianceMarkov.spec with valid := Valid }

end LongTails.Setups.HighDimensionalPositiveVarianceMarkov
