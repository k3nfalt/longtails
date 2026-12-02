import LongTails.Algorithms.HolderNoiseVarianceReduction
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

namespace OracleTemplate.LevelAllocation

open DyadicHolder

def multiplicity (J j : ℕ) := 2 ^ (J - 1 - j)

noncomputable def variance (η M ν σ : ℝ) (j : ℕ) : ℝ :=
  min (M * (2 ^ j * η) ^ (2 * ν)) (4 * σ ^ 2)

noncomputable def weight (c V : ℝ) := Real.sqrt (c * V)

noncomputable def totalWeight (J : ℕ) (η M ν σ : ℝ) :=
  weight 1 (σ ^ 2) + ∑ j ∈ Finset.range J, weight (multiplicity J j) (variance η M ν σ j)

noncomputable def batchSize (v Z c V : ℝ) : ℕ :=
  max 1 ⌈Z / v * Real.sqrt (V / c)⌉₊

noncomputable def depth (L Δ ε : ℝ) := Nat.clog 2 ⌈16 * (L * Δ / ε ^ 2)⌉₊

noncomputable def config (L M ν σ Δ ε : ℝ) : DyadicConfig :=
  let J := depth L Δ ε
  let η := ε / (4 * L)
  let Z := totalWeight J η M ν σ
  let b := batchSize (ε ^ 2 / 16) Z
  ⟨η, 2 ^ J - 1, J, b 1 (σ ^ 2), fun j => b (multiplicity J j) (variance η M ν σ j)⟩

end OracleTemplate.LevelAllocation
