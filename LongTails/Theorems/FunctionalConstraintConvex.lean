import LongTails.Setups.FunctionalConstraintConvex
import LongTails.Proofs.FunctionalConstraintConvex
import LongTails.Proofs.Execution
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory

namespace OracleTemplate.FunctionalConstraintConvex

open LongTails.Setups.FunctionalConstraintConvex

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  max 1 ⌈5 * q.L * q.R ^ 2 / (2 * q.ε ^ 2)⌉₊

theorem result : Convergence LongTails.Setups.FunctionalConstraintConvex.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => budget p 0)
  refine ⟨fun q => algorithm q, ?_, fun _ _ => trivial⟩
  intro q hq f O h
  rcases hq with ⟨hL1, hR, hε, hε1⟩
  rcases h with ⟨hconv1, hconv2, hg1, hg2, hlip1, hlip2, hgrad2, hval2, hglobal,
    ⟨xstar, hmin, hfeas_star, hdist⟩, _hfeaspoint, hO⟩
  let K := max 1 ⌈5 * q.L * q.R ^ 2 / (2 * q.ε ^ 2)⌉₊
  have hL : 0 < q.L := lt_of_lt_of_le zero_lt_one hL1
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hbudget : max 1 ⌈penaltySmoothness q * q.R ^ 2 / (2 * q.ε)⌉₊ ≤ K := by
    apply max_le_max le_rfl
    apply Nat.ceil_le_ceil
    have hps : penaltySmoothness q ≤ 5 * q.L / q.ε := by
      dsimp [penaltySmoothness, penaltyCoefficient]
      have h1 : 1 + q.L ≤ 2 * q.L := by linarith
      have h2 : 2 / q.ε * (1 + q.L) ≤ 2 / q.ε * (2 * q.L) := by gcongr
      have h3 : q.L + 2 / q.ε * (2 * q.L) = q.L + 4 * q.L / q.ε := by
        field_simp
        norm_num
      have hLε : q.L * q.ε ≤ q.L := by nlinarith [hL.le, hε.le, hε1]
      have h4 : q.L + 4 * q.L / q.ε ≤ 5 * q.L / q.ε := by
        calc
          q.L + 4 * q.L / q.ε = (q.L * q.ε + 4 * q.L) / q.ε := by
            field_simp
          _ ≤ (q.L + 4 * q.L) / q.ε := by gcongr
          _ = 5 * q.L / q.ε := by ring
      linarith
    have hR2 : 0 ≤ q.R ^ 2 := sq_nonneg q.R
    calc
      penaltySmoothness q * q.R ^ 2 / (2 * q.ε) ≤
          (5 * q.L / q.ε) * q.R ^ 2 / (2 * q.ε) := by gcongr
      _ = 5 * q.L * q.R ^ 2 / (2 * q.ε ^ 2) := by
        field_simp [hε.ne']
  have hacc := gd_penalty_accuracy q f hL hR hε hconv1 hconv2 hg1 hg2 hlip1 hlip2
    hgrad2 hval2 hglobal hmin hfeas_star hdist hbudget
  let xK := (fun x => x - stepSize q • objectiveGradient q f x)^[K] q.x0
  let result := fun seed : (algorithm q).Seed × ((k : ℕ) → O.Seed k) =>
    execute O (algorithm q) (fun _ => K) seed.1 seed.2
  have hresult : result = fun _ => xK := by
    funext seed
    exact execute_algorithm q f O hO K seed.1 seed.2
  change Measurable result ∧ ∃ xstar, IsMinOn f.1 Set.univ xstar ∧
    Integrable (fun ω => f.1 (result ω) - f.1 xstar)
      (((algorithm q).law : Measure _).prod (O.law : Measure _)) ∧
    (∫ ω, f.1 (result ω) - f.1 xstar
      ∂(((algorithm q).law : Measure _).prod (O.law : Measure _))) ≤ q.ε ∧
    ∀ᵐ ω ∂(((algorithm q).law : Measure _).prod (O.law : Measure _)),
      f.2 (result ω) ≤ q.ε
  rw [hresult]
  refine ⟨measurable_const, xstar, hmin, ?_, ?_, ?_⟩
  · exact integrable_const _
  · rw [integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact hacc.1
  · exact Filter.Eventually.of_forall (fun _ => hacc.2)

end OracleTemplate.FunctionalConstraintConvex
