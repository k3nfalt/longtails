import LongTails.Proofs.ByzantineMedianGroupSgdConvergence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory
open DistributedTemplate

namespace LongTails.Theorems.ByzantineDistributedConvex

open LongTails.Setups.ByzantineDistributedConvex
open LongTails.Algorithms.ByzantineMedianGroupSgd
open LongTails.Proofs.ByzantineMedianGroupSgdConvergence

noncomputable def budget (p : Params) : Time :=
  timeBudget p (config p)

lemma byzantine_free (p : Params) (S : Finset (Fin p.n)) (hf : p.f = 0)
    (hS : S.card ≤ p.f) : S = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [hf] at hS
  exact Nat.eq_zero_of_le_zero hS

theorem result : DistributedTemplate.TimedConvergence spec budget := by
  refine ⟨fun q => algorithm q (config q), ?_⟩
  intro p hp
  change Params at p
  dsimp only [spec]
  constructor
  · trivial
  · intro I O hO
    rcases hp with ⟨hfn, hL, hR, hσ, hB, hε, hnoise1, hnoise2⟩
    rcases hO with ⟨hconv, hgrad, hlip, ⟨xstar, hmin, hx0⟩, S, g, μ, P,
      hS, hOeq, hIID, hgmeas, hgood, hsg, hbyz⟩
    subst O
    refine ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun seed => by
        have h := LongTails.Proofs.ByzantineMedianGroupSgdExecution.finiteEvents
          (config p) g P seed.1 seed.2
        simpa [budget] using h)
    · have hexec : ∀ seed : Fin (config p).iterations × Samples p,
          execute (system p g P) (algorithm p (config p)) (budget p) seed.1 seed.2 =
            output p (config p) g seed := by
        intro seed
        simpa [budget] using
          LongTails.Proofs.ByzantineMedianGroupSgdExecution.execute_output
            (config p) g P seed.2 seed.1
      have hW : (↑(1 : ℕ+) : ℕ) = 1 := rfl
      rw [hW] at *
      simp only [hexec]
      refine ⟨?_, xstar, hmin, ?_, ?_⟩
      · convert measurable_output hfn (config p) S g I hgood hS using 1
      · convert integrable_output_gap hfn (config p) S I hgood hS
            (xstar := xstar) (g := g) (P := P) using 1
        · simp [algorithm, system]
        · rfl
        · rfl
      · have hη : 0 < (config p).η := by
          dsimp [config]
          positivity
        have hηL : (config p).η * p.L ≤ 1 / 2 := by
          dsimp [config]
          field_simp
          norm_num
        have hxstar : ‖xstar - p.x0‖ ≤ p.R := by
          simpa only [norm_sub_rev] using hx0
        have hsum := gd_average_bound (config p) I hL hη hηL hconv hgrad hlip
          hmin hR.le hxstar (config p).iterations
        have heq := output_integral_eq hfn (config p) S I hgood hS
          (xstar := xstar) (g := g) (P := P)
        have heq' : (∫ seed : (algorithm p (config p)).Seed × (system p g P).Seed,
            I (output p (config p) g seed) - I xstar
            ∂(((algorithm p (config p)).law).toMeasure.prod
              ((system p g P).law).toMeasure)) =
            (1 / ((config p).iterations : ℝ)) *
              ∑ k ∈ Finset.range ((config p).iterations : ℕ),
                (I (gdTrajectory p (config p) I k) - I xstar) := by
          convert heq using 1
          simp [algorithm, system]
        rw [show (law (system p g P) (algorithm p (config p)) : Measure _) =
            (((algorithm p (config p)).law).toMeasure.prod
              ((system p g P).law).toMeasure) from rfl]
        rw [heq']
        have hKpos : (0 : ℝ) < ((config p).iterations : ℝ) := by
          exact_mod_cast (config p).iterations.pos
        have hstep : (1 / ((config p).iterations : ℝ)) *
            (∑ k ∈ Finset.range ((config p).iterations : ℕ),
              (I (gdTrajectory p (config p) I k) - I xstar)) ≤
            (1 / ((config p).iterations : ℝ)) *
              (‖p.x0 - xstar‖ ^ 2 / (config p).η) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have hKge : 64 * p.L * p.R ^ 2 / p.ε ≤ ((config p).iterations : ℝ) := by
          have hceil : 64 * p.L * p.R ^ 2 / p.ε ≤
              (⌈64 * p.L * p.R ^ 2 / p.ε⌉₊ : ℝ) := Nat.le_ceil _
          have hmax : ((⌈64 * p.L * p.R ^ 2 / p.ε⌉₊ : ℕ) : ℝ) ≤
              ((config p).iterations : ℝ) := by
            exact_mod_cast (show ⌈64 * p.L * p.R ^ 2 / p.ε⌉₊ ≤ (config p).iterations from by
              dsimp [config, iterations]
              exact le_max_right _ _)
          exact hceil.trans hmax
        have harith : (1 / ((config p).iterations : ℝ)) *
            (‖p.x0 - xstar‖ ^ 2 / (config p).η) ≤ p.ε := by
          have hx0sq : ‖p.x0 - xstar‖ ^ 2 ≤ p.R ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx0 2
          have heq : (1 / ((config p).iterations : ℝ)) *
              (‖p.x0 - xstar‖ ^ 2 / (config p).η) =
              16 * p.L * ‖p.x0 - xstar‖ ^ 2 / ((config p).iterations : ℝ) := by
            dsimp [config]
            field_simp [hKpos.ne', hL.ne']
          rw [heq]
          have h1 : 16 * p.L * ‖p.x0 - xstar‖ ^ 2 / ((config p).iterations : ℝ) ≤
              16 * p.L * p.R ^ 2 / ((config p).iterations : ℝ) := by
            gcongr
          have h2 : 16 * p.L * p.R ^ 2 / ((config p).iterations : ℝ) ≤ p.ε := by
            rw [div_le_iff₀ hKpos]
            have h := hKge
            rw [div_le_iff₀ hε] at h
            nlinarith
          exact h1.trans h2
        exact hstep.trans harith

end LongTails.Theorems.ByzantineDistributedConvex
