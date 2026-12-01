import LongTails.Setups.FlatPreferenceConvex
import LongTails.Algorithms.FlatPreferenceSearch
import LongTails.Proofs.PreferenceGlobalSearch
import LongTails.Proofs.PreferenceGlobalCosts

open OracleTemplate
open LongTails.Setups.FlatPreferenceConvex (spec)
open LongTails.Algorithms.FlatPreferenceSearch (algorithm search)
open LongTails.Proofs.PreferenceGlobalCosts (zero_cost simplified_cost)
open LongTails.Proofs.PreferenceGlobalSearch (successful_execution)

namespace LongTails.Theorems.FlatPreferenceConvexUpperBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let q := p.k + 1
  let R := max 1 (2 * p.G / p.r)
  let κ := 1 + p.C / p.c
  let F := (65536 : ℝ)^q * q * κ^2
  let U := if q = 2 then 10 + Real.log p.d else 1
  let L := Real.log (1024 * R / p.δ)
  if (p.G : ℝ) ≤ p.ε then 0 else
    ⌈(2 : ℝ)^26 * R * (q * κ^3 / p.c * (2 * R / p.ε)^q)^2 *
      (((2 : ℝ)^60 * p.d)^q * U * (L + Real.log U) +
        ((2 : ℝ)^(13*q + 22) * F^(2*(q - 1)) * p.d)^2 * L)⌉₊

theorem result : Convergence LongTails.Setups.FlatPreferenceConvex.spec budget := by
  refine ⟨algorithm,?_,fun _ _ => trivial⟩
  intro p hp I O hO
  apply successful_execution p hp I O hO (budget p 0)
  by_cases h : (p.G:ℝ) ≤ p.ε
  · simp only [budget,ite_eq_left h,zero_cost hp.2.2.2.2.2.2.1 h,le_refl]
  · simpa only [budget,ite_eq_right h] using simplified_cost hp

end LongTails.Theorems.FlatPreferenceConvexUpperBound
