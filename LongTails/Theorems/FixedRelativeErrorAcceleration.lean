import LongTails.Setups.RelativeErrorSmoothConvex
import LongTails.Proofs.GradedEnvelopeBudget

namespace LongTails.Theorems.FixedRelativeErrorAcceleration

open OracleTemplate LongTails.Setups.RelativeErrorSmoothConvex
open LongTails.Algorithms.GradedEnvelope LongTails.Proofs.GradedEnvelope

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let T := p.L * p.R ^ 2 / p.ε
  let A := T / (1 - p.α)
  let N := 7 * Real.sqrt A + 11 * p.α ^ 2 * A
  if 0 < p.α ∧ p.α ≤ 1 / 16 then
    let S := Real.sqrt (2 + T)
    let d := ⌈Real.log S / (-Real.log (32 * p.α ^ 2))⌉₊
    ⌈min N (2 * S * (46 + 15 * (Real.log S / d)) ^ d)⌉₊
  else ⌈N⌉₊

theorem result : Convergence LongTails.Setups.RelativeErrorSmoothConvex.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => budget p 0)
  refine ⟨fun p => selectedOutput p.L p.R p.ε p.α (budget p 0) p.x0, ?_, fun _ _ => trivial⟩
  rintro p ⟨hL, hα, hα1, _, hε⟩ f O ⟨_, hl, hu, herr, xs, hm, hx⟩
  refine ⟨xs, hm, Filter.Eventually.of_forall ?_⟩
  let T := p.L * p.R ^ 2 / p.ε
  let A := T / (1 - p.α)
  let N := 7 * Real.sqrt A + 11 * p.α ^ 2 * A
  dsimp only [selectedOutput]
  by_cases hn : N ≤ (budget p 0 : ℝ)
  · rw [ite_eq_left hn]
    rintro ⟨seed, ξ⟩
    exact RelativeErrorConvex.execute_accuracy hL hα hα1 hε hl hu hm hx O herr (budget p 0)
      ((old_cost _ _ _ _).le.trans hn) seed ξ
  rw [ite_eq_right hn]
  have hs : 0 < p.α ∧ p.α ≤ 1 / 16 := by
    by_contra h
    apply hn
    simp only [budget, ite_eq_right h]
    exact Nat.le_ceil _
  obtain ⟨hd, hb, ha, hscale⟩ := tuning (R := p.R) hL hε hs.1 hs.2
  rintro ⟨seed, ξ⟩
  apply execute_accuracy ⟨hL, hl, hu⟩ hb ha (fun z => hm (Set.mem_univ z)) hx hd hscale O herr
  rw [factor_cost (show 0 ≤ T by unfold T; positivity) hd]
  have ht : 0 ≤ 2 + p.L * p.R ^ 2 / p.ε := by positivity
  simp only [budget, ite_eq_left hs, Real.log_sqrt ht, div_div (Real.log _) 2,
    one_div (32 * p.α ^ 2), Real.log_inv] at hn ⊢
  exact (min_le_iff.mp (Nat.le_ceil _)).resolve_left hn

end LongTails.Theorems.FixedRelativeErrorAcceleration
