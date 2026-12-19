import LongTails.Setups.StochasticFullHessianSosp
import LongTails.Proofs.CurvatureProbability
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.StochasticFullHessianSospLowerBound

open OracleTemplate LongTails.Setups.StochasticFullHessianSosp
open LongTails.Proofs LongTails.Proofs.CurvatureTuning

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let γ := Real.sqrt (p.ρ * p.ε)
  let D := p.Δ * γ / p.ε ^ 2
  let b := min (p.σ / p.ε) (p.τ / γ)
  ⌊D * b ^ 2 * Real.log p.d / 2 ^ 780⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.StochasticFullHessianSosp.spec budget := by
  intro p hp A _ n hn
  have hM : NeZero (M p) := ⟨by unfold M; positivity⟩
  have hB : NeZero (B p) := ⟨Nat.ne_of_gt (sizes hp).2.1⟩
  have hd := (dimension hp).2.2.2.2
  have ht : n 0 ≤ ⌊limit p⌋₊ := Nat.lt_succ_iff.mp (hn 0)
  have hN := (Nat.cast_le (α := ℝ)).mpr ht |>.trans (Nat.floor_le (limit_nonneg hp))
  obtain ⟨θ, hθ⟩ := CurvatureProbability.failure hp hd A (n 0) hN
  have he : n = fun _ => n 0 := funext fun i => congrArg n (Subsingleton.elim i 0)
  rw [he]
  exact ⟨CurvatureInstance.hard hd θ, CurvatureExecution.oracle hd (r p) (a p) (B p) θ,
    CurvatureInstance.admissible hp hd θ, hθ⟩

end LongTails.Theorems.StochasticFullHessianSospLowerBound
