import LongTails.Setups.SubmodularMaximization
import LongTails.Proofs.SubmodularMaximization

namespace OracleTemplate.SubmodularMaximization

open MeasureTheory
open LongTails.Setups.SubmodularMaximization

open scoped RealInnerProductSpace

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌈(p.d : ℝ) / (2 * p.ε)⌉₊ + 2

theorem result : Convergence LongTails.Setups.SubmodularMaximization.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => ⌈(p.d : ℝ) / (2 * p.ε)⌉₊ + 2)
  refine ⟨fun p => frankWolfe p.d, ?_, fun _ _ => trivial⟩
  intro p hp f O ho
  rcases hp with ⟨hεpos, hε1⟩
  rcases ho with ⟨hmono, hsub, hf0, hnonneg, hgrad, hsmooth, hans⟩
  dsimp only [spec]
  let T : ℕ := ⌈(p.d : ℝ) / (2 * p.ε)⌉₊ + 2
  let c : ℝ := (T : ℝ) / ((T : ℝ) + 1)
  let run := fun seed : (frankWolfe p.d).Seed × ((k : ℕ) → O.Seed k) =>
    execute O (frankWolfe p.d) (fun _ => T) seed.1 seed.2
  have hrun : run = fun _ => c • ones p.d := by
    funext seed
    refine execute_frankWolfe p.d f O hans (fun x i => ?_) T seed.1 seed.2
    exact grad_coord_nonneg hgrad hmono x i
  change Measurable run ∧ ∃ xstar, IsMaxOn f (box p.d) xstar ∧
    ∀ᵐ ω ∂(((frankWolfe p.d).law : Measure _).prod (O.law : Measure _)),
      (1 - Real.exp (-1)) * f xstar - p.ε ≤ f (run ω)
  refine ⟨?_, ones p.d, ones_is_max hmono, ?_⟩
  · rw [hrun]
    exact measurable_const
  · filter_upwards with seed
    rw [hrun]
    have hT2 : 2 ≤ T := by
      simp only [T]
      omega
    have hcnonneg : (0 : ℝ) ≤ c := by
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := by positivity
      exact div_nonneg hTnn (by positivity)
    have hc1 : c ≤ 1 := by
      simpa [c] using fw_coeff_le_one T
    have hone_minus : (0 : ℝ) ≤ 1 - c := by linarith
    have hcoord : ∀ i, coord i (c • ones p.d) ≤ coord i (ones p.d) := by
      intro i
      rw [coord_smul_ones]
      simpa [coord, ones] using hc1
    have hsec := secant (f := f) hgrad hsub hcoord
    have hgradle : ⟪gradient f (c • ones p.d), ones p.d⟫ ≤ ⟪gradient f 0, ones p.d⟫ := by
      have hsum : ∀ i : Fin p.d, coord i (gradient f (c • ones p.d)) ≤ coord i (gradient f 0) := by
        intro i
        exact grad_coord_antitone hgrad hsub (x := (0 : Point p.d)) (fun j => by
          rw [show coord j (0 : Point p.d) = 0 by simp [coord]]
          rw [coord_smul_ones]
          exact hcnonneg) i
      calc ⟪gradient f (c • ones p.d), ones p.d⟫
          = ∑ i : Fin p.d, coord i (gradient f (c • ones p.d)) := inner_ones_eq_sum p.d _
        _ ≤ ∑ i : Fin p.d, coord i (gradient f 0) := Finset.sum_le_sum (fun i _ => hsum i)
        _ = ⟪gradient f 0, ones p.d⟫ := (inner_ones_eq_sum p.d _).symm
    have hz := grad_zero_inner_le (f := f) hgrad hsmooth hf0
    have hnorm := norm_ones_sq p.d
    have hsubsmul : ones p.d - c • ones p.d = (1 - c) • ones p.d := ones_sub_smul p.d c
    rw [hsubsmul, real_inner_smul_right] at hsec
    have htight : f (ones p.d) - f (c • ones p.d) ≤
        (1 - c) * (f (ones p.d) + (p.d : ℝ) / 2) := by
      calc f (ones p.d) - f (c • ones p.d)
          ≤ (1 - c) * ⟪gradient f (c • ones p.d), ones p.d⟫ := hsec
        _ ≤ (1 - c) * ⟪gradient f 0, ones p.d⟫ :=
            mul_le_mul_of_nonneg_left hgradle hone_minus
        _ ≤ (1 - c) * (f (ones p.d) + ‖ones p.d‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hz hone_minus
        _ = (1 - c) * (f (ones p.d) + (p.d : ℝ) / 2) := by rw [hnorm]
    have hc23 : (2 : ℝ) / 3 ≤ c := by
      have hT2' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      show (2 : ℝ) / 3 ≤ (T : ℝ) / ((T : ℝ) + 1)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)]
      nlinarith
    have hde : (1 - c) * ((p.d : ℝ) / 2) ≤ p.ε := by
      have hdle := budget_d_le p.d p.ε hεpos
      have hTval : ((T : ℝ) + 1) = ((⌈(p.d : ℝ) / (2 * p.ε)⌉₊ + 2 : ℕ) : ℝ) + 1 := by
        simp [T]
      have h1 : (1 - c) = 1 / ((T : ℝ) + 1) := by
        simpa [c] using one_sub_fw_coeff T
      have hden : (0 : ℝ) < 2 * ((T : ℝ) + 1) := by positivity
      have h2 : (1 - c) * ((p.d : ℝ) / 2) = (p.d : ℝ) / (2 * ((T : ℝ) + 1)) := by
        rw [h1]
        field_simp
      rw [h2, div_le_iff₀ hden]
      nlinarith [hdle]
    have hexp : (1 : ℝ) - Real.exp (-1) ≤ c := le_trans one_sub_exp_neg_one_le hc23
    have hfnonneg : 0 ≤ f (ones p.d) := hnonneg _
    have key1 : c * f (ones p.d) - p.ε ≤ f (c • ones p.d) := by
      have hsplit : (1 - c) * (f (ones p.d) + (p.d : ℝ) / 2)
          = (1 - c) * f (ones p.d) + (1 - c) * ((p.d : ℝ) / 2) := by ring
      rw [hsplit] at htight
      linarith
    have key2 : (1 - Real.exp (-1)) * f (ones p.d) ≤ c * f (ones p.d) :=
      mul_le_mul_of_nonneg_right hexp hfnonneg
    linarith

end OracleTemplate.SubmodularMaximization
