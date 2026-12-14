import LongTails.Setups.HolderSmoothNonconvex
import LongTails.Proofs.HolderGd

open MeasureTheory OracleTemplate

namespace LongTails.Theorems.HolderSmoothNonconvexUpperBound

open LongTails.Setups.HolderSmoothNonconvex LongTails.Algorithms.HolderGd
open LongTails.Proofs.HolderGd

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ => ⌊2 * p.Δ * (2 * p.H) ^ (1 / p.ν) / p.ε ^ ((1 + p.ν) / p.ν)⌋₊ + 1

theorem result :
    Convergence LongTails.Setups.HolderSmoothNonconvex.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => budget p 0)
  refine ⟨fun p => holderGd p.H p.ν p.ε p.x0, ?_, fun _ _ => trivial⟩
  rintro p ⟨hH, hν, hν1, -, hε⟩ f oracle ⟨hg, hh, hΔ, hanswer⟩
  let K := ⌊2 * p.Δ * (2 * p.H) ^ (1 / p.ν) / p.ε ^ ((1 + p.ν) / p.ν)⌋₊ + 1
  let out := (fun y => gdStep p.H p.ν p.ε y (gradient f y))^[K] p.x0
  have hK : 2 * p.Δ / (stepSize p.H p.ν p.ε * p.ε ^ 2) < (K : ℝ) := by
    have e : 2 * p.Δ / (stepSize p.H p.ν p.ε * p.ε ^ 2) =
        2 * p.Δ * (2 * p.H) ^ (1 / p.ν) / p.ε ^ ((1 + p.ν) / p.ν) := by
      rw [budget_form p.H p.ν p.ε hH hν hε]
      have h1 : 0 < (2 * p.H) ^ (1 / p.ν) := Real.rpow_pos_of_pos (by positivity) _
      have h2 : 0 < p.ε ^ ((1 + p.ν) / p.ν) := Real.rpow_pos_of_pos hε _
      field_simp
    rw [e]
    simp only [K]
    push_cast
    exact Nat.lt_floor_add_one _
  have ha := iterate_accuracy f p.H p.ν p.Δ p.ε p.x0 hH hν hν1 hε hg hh hΔ K hK
  have he : ∀ seed : (holderGd p.H p.ν p.ε p.x0).Seed × ((k : ℕ) → oracle.Seed k),
      execute oracle (holderGd p.H p.ν p.ε p.x0) (fun _ => K) seed.1 seed.2 = out := by
    rintro ⟨s, ξ⟩
    rw [execute_eq_of_answer_eq oracle (fun x => (f x, gradient f x))
      (fun k x seed => hanswer k seed x)]
    exact execute_iterate (fun x => (f x, gradient f x)) (holderGd p.H p.ν p.ε p.x0) K s
  change spec.successful p f (fun seed : (holderGd p.H p.ν p.ε p.x0).Seed × ((k : ℕ) → oracle.Seed k) =>
    (execute oracle (holderGd p.H p.ν p.ε p.x0) (fun _ => K) seed.1 seed.2)) _
  rw [funext he]
  dsimp only [spec, ProbabilityMeasure.coe_mk]
  exact ⟨measurable_const, integrable_const _,
    by simpa only [integral_const, probReal_univ, one_smul] using ha⟩

end LongTails.Theorems.HolderSmoothNonconvexUpperBound
