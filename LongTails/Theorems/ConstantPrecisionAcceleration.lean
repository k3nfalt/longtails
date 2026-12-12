import LongTails.Setups.RelativeErrorSmoothConvex
import LongTails.Proofs.Execution
import LongTails.Proofs.DampedAccelerated
import LongTails.Proofs.SparseEnvelopeGuarantee

namespace LongTails.Theorems.ConstantPrecisionAcceleration

open OracleTemplate LongTails.Setups.RelativeErrorSmoothConvex
open LongTails.Algorithms.SparseEnvelope
open OracleTemplate.RelativeErrorConvex (dampedAccelerated damping)

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let V := p.L * p.R ^ 2 / ((1 - p.α) * p.ε)
  let N := ⌈7 * Real.sqrt V + 11 * p.α ^ 2 * V⌉₊
  let T := max 2 (p.L * p.R ^ 2 / p.ε)
  let a := max (2048 * p.α ^ 2) T⁻¹
  let d := ⌈Real.log T / (-2 * Real.log a)⌉₊
  let k := 16 * T ^ (1 / (2 * (d : ℝ)))
  if p.α ≤ 1 / 64 then min N (2 * (4 * ⌈16 * k * Real.log k⌉₊) ^ d) else N

theorem result : Convergence LongTails.Setups.RelativeErrorSmoothConvex.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => budget p 0)
  refine ⟨fun p =>
    let V := p.L * p.R ^ 2 / ((1 - p.α) * p.ε)
    if ⌈7 * Real.sqrt V + 11 * p.α ^ 2 * V⌉₊ ≤ budget p 0 then
      dampedAccelerated p.L (damping p.α (budget p 0)) p.x0
    else
      let T := max 2 (p.L * p.R ^ 2 / p.ε)
      let a := max (2048 * p.α ^ 2) T⁻¹
      let d := ⌈Real.log T / (-2 * Real.log a)⌉₊
      let k := 16 * T ^ (1 / (2 * (d : ℝ)))
      sparseEnvelopeOutput p.L (k ^ 2 / 256) k⁻¹ ⌈16 * k * Real.log k⌉₊ d p.x0,
    ?_, fun _ _ => trivial⟩
  rintro p ⟨hL, ha, ha1, -, hε⟩
  rintro f O ⟨-, hlo, hup, herr, u, hmin, hdist⟩
  refine ⟨u, hmin, Filter.Eventually.of_forall ?_⟩
  dsimp only
  let V := p.L * p.R ^ 2 / ((1 - p.α) * p.ε)
  by_cases hN : ⌈7 * Real.sqrt V + 11 * p.α ^ 2 * V⌉₊ ≤ budget p 0
  · dsimp only [V] at hN
    erw [ite_eq_left hN]
    rintro ⟨seed, ξ⟩
    refine RelativeErrorConvex.execute_accuracy hL ha ha1 hε hlo hup hmin hdist O herr
      (budget p 0) ?_ seed ξ
    rw [show 11 * p.α ^ 2 * p.L * p.R ^ 2 / ((1 - p.α) * p.ε) =
      11 * p.α ^ 2 * (p.L * p.R ^ 2 / ((1 - p.α) * p.ε)) by ring]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  · dsimp only [V] at hN
    erw [ite_eq_right hN]
    have hs : p.α ≤ 1 / 64 := by
      by_contra hn
      exact hN (by simp only [budget, ite_eq_right hn, le_refl])
    simp only [budget, ite_eq_left hs, le_min_iff, le_refl, true_and] at hN
    simp only [budget, ite_eq_left hs, min_eq_right (le_of_not_ge hN)]
    rintro ⟨seed, ξ⟩
    exact LongTails.Proofs.SparseEnvelope.execute_accuracy ⟨hL, hlo, hup⟩ hε ha hs
      (fun x => hmin (Set.mem_univ x)) hdist O herr seed ξ

end LongTails.Theorems.ConstantPrecisionAcceleration
