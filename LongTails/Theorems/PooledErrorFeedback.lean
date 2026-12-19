import LongTails.Setups.PooledErrorFeedback
import LongTails.Proofs.PooledFeedbackUpper
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory
open LongTails.Setups.PooledErrorFeedback LongTails.Algorithms.PooledErrorFeedback
open LongTails.Proofs.PooledFeedback

namespace OracleTemplate.PooledErrorFeedback

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let N := ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊
  let m := 1 + ⌊16 * p.D * Real.sqrt (N / (p.L * p.ε))⌋₊
  if p.L * p.R ^ 2 ≤ 2 * p.ε then 0 else 2 * m * N

theorem result : Convergence LongTails.Setups.PooledErrorFeedback.spec budget := by
  let rounds (p : Params) := ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊
  let width (p : Params) := 1 + ⌊16 * p.D * Real.sqrt (rounds p / (p.L * p.ε))⌋₊
  refine ⟨fun p => method (E := Point p) p.L (width p), ?_, fun _ _ => trivial⟩
  intro p hp f o ho
  change Params at p
  change Point p → ℝ at f
  obtain ⟨hL,hR,hD,hε⟩ := hp
  obtain ⟨⟨hc,hg,hl,u,hmin,hu⟩,r,hr,hb,rfl⟩ := ho
  let x := execute (device (gradient f) r) (method (E := Point p) p.L (width p)) (budget p)
  have hx : f x - f u ≤ p.ε := by
    by_cases h : p.L * p.R ^ 2 ≤ 2 * p.ε
    · have hz : x = 0 := by
        unfold x
        rw [show budget p = fun _ => 0 by funext; simp [budget, h]]
        erw [execute_device (gradient f) r (method p.L (width p)) 0 () (fun _ => ())]
        rfl
      have h0 : gradient f u = 0 := by
        simp [gradient, (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero]
      have hs := Gradient.smooth_upper_bound hg hl u 0
      simp only [h0, inner_zero_left, add_zero, zero_sub, norm_neg] at hs
      rw [hz]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hL.le]
    have hN : 0 < rounds p := by unfold rounds; positivity
    have hm : 0 < width p := Nat.add_pos_left Nat.one_pos _
    have hw : 16 * p.D * Real.sqrt (rounds p / (p.L * p.ε)) < width p := by
      unfold width
      rw [Nat.add_comm, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    unfold x
    rw [show budget p = fun _ => 2 * width p * rounds p by
      funext; simp [budget, h, width, rounds]]
    exact tune hL hD hε hN (Nat.le_ceil _) hw _
      (run_rate hL hc hg hl u hmin hu r hr hb _ _ hN hm)
  have hconst {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
      Integrable (fun _ => f x - f u) (P : Measure Ω) ∧
      (∫ _ω, f x - f u ∂(P : Measure Ω)) ≤ p.ε := by
    exact ⟨integrable_const _, by simpa using hx⟩
  exact ⟨u, hmin, fun _ => hx, hconst _⟩

end OracleTemplate.PooledErrorFeedback
