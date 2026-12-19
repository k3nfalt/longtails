import LongTails.TemplateLowerBound
import LongTails.Setups.StrongFiniteSumHessian
import LongTails.Proofs.StrongComponentBudget

namespace LongTails.Theorems.StrongFiniteSumHessianLowerBound

open OracleTemplate Real

noncomputable def budget : (let S := LongTails.Setups.StrongFiniteSumHessian.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let B := p.μ * sqrt p.n / p.H
  let r := min p.R B
  let K := (p.H * p.R^3 / (sqrt p.n * (p.ε + p.μ * p.R^2))) ^ (2 / 7 : ℝ)
  let D := (p.d / (p.n : ℝ)^3) ^ (1 / 10 : ℝ)
  ⌊p.n * (1 + min K D + log (1 + log (1 + p.μ * r^2 / p.ε) / (1 + log (B / r)))) / 2^24⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.StrongFiniteSumHessian.spec budget := by
  intro p hp A _ b hb
  apply LongTails.Proofs.StrongComponentBudget.failure hp A b
  have h := hb 0
  simp only [budget, Nat.lt_succ_iff] at h
  obtain ⟨hn,_,hH,hm,hR,he⟩ := hp
  refine (Nat.cast_le.mpr h).trans (Nat.floor_le ?_)
  have hB : 0 < p.μ * sqrt p.n / p.H := by positivity
  have hl := LongTails.Proofs.NestedComponentTuning.depth_nonneg
    (lt_min hR hB) (min_le_right _ _) hm he
  unfold LongTails.Proofs.NestedComponentTuning.depth at hl
  positivity

end LongTails.Theorems.StrongFiniteSumHessianLowerBound
