import LongTails.Setups.HiddenGeometry
import LongTails.Proofs.AdaptiveGeometryExecution

namespace LongTails.Theorems.AdaptiveGeometry

open OracleTemplate LongTails.Algorithms.AdaptiveGeometry LongTails.Proofs.AdaptiveGeometry

noncomputable def budget :
    (let S := LongTails.Setups.HiddenGeometry.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  8 * ⌈8 * p.J + 16 * Real.sqrt ((p.ρ * p.R ^ 2 + p.J * p.B) / p.ε)⌉₊

theorem result : Convergence LongTails.Setups.HiddenGeometry.spec budget := by
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  rintro p ⟨hR, he, hρ, _, hB⟩ f O ⟨P, g, u, hP, hJ, m, ho⟩
  refine ⟨u, m.minimum, Filter.Eventually.of_forall ?_⟩
  intro seed
  let N := ⌈8 * p.J + 16 * Real.sqrt ((p.ρ * p.R ^ 2 + p.J * p.B) / p.ε)⌉₊
  change f (execute O (algorithm p.toPublic) (fun _ => 8 * N) seed.1 seed.2) - f u ≤ p.ε
  rw [show 8 * N = 2 * (4 * N) by omega, execute_rounds p.toPublic g O ho]
  apply accuracy ⟨hR, he, hρ, hP, hB⟩ m N
  refine le_trans ?_ (Nat.le_ceil _)
  simp only [threshold, info]
  gcongr

end LongTails.Theorems.AdaptiveGeometry
