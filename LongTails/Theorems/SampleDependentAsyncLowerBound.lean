import Mathlib.Algebra.Order.Floor.Semifield
import LongTails.Setups.SampleDependentAsync
import LongTails.Proofs.SampleAsyncFailure

open OracleTemplate LongTails.Setups.SampleDependentAsync LongTails.Proofs.SampleAsync

namespace LongTails.Theorems.SampleDependentAsyncLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let K := ⌊min (p.L*p.Δ) (p.G^2) / (2^22 * p.ε^2)⌋₊
  let V := p.σ^2 / (2^20 * p.ε^2)
  let R := 1 + ⌊min V (p.G / (8192*p.ε))⌋₊
  let M := 1 + ⌊min V (p.G^2 / (2^24*p.ε^2))⌋₊
  let B := ⌊((K * max (p.W.val * R) M : ℕ) : ℝ) / ((16 : ℕ) : ℝ)⌋₊
  if 16 ≤ K ∧ M * (K + 2^31 * (B+1) * K^3) ≤ p.d.val then B else 0

theorem result : NonConvergence LongTails.Setups.SampleDependentAsync.spec budget := by
  intro p hv A _ b hb
  have h := hb 0
  simp only [budget, Nat.floor_div_eq_div] at h
  change b 0 < if 16 ≤ links p ∧
      many p * (links p + 2^31 * (links p * factor p / 16 + 1) * links p^3) ≤ p.d.val
    then links p * factor p / 16 else 0 at h
  split at h
  · rename_i he
    have e : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim _ _)
    obtain ⟨f,O,ha,hu⟩ := hard_exists hv A (b 0) he.1 h he.2
    exact ⟨f,O,ha,by rw [e]; exact hu⟩
  · omega

end LongTails.Theorems.SampleDependentAsyncLowerBound
