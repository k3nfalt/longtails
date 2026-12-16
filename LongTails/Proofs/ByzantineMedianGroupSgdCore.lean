import LongTails.Proofs.AdaptiveEntropicCenter
import LongTails.Setups.ByzantineDistributedConvex

open MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.ByzantineMedianGroupSgdCore

open OracleTemplate.AdaptiveHeavyTailSimplex
open LongTails.Setups.AdaptiveHeavyTailSimplex

lemma dualNorm_nonneg {d : ℕ} (x : Vector d) : 0 ≤ dualNorm x := by
  dsimp [dualNorm]
  positivity

lemma euclidean_sq_le_card_mul_dualNorm_sq {d : ℕ} (x : Vector d) :
    ‖x‖ ^ 2 ≤ (d : ℝ) * dualNorm x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord (i : Fin d) : |x i| ≤ dualNorm x := by
    dsimp [dualNorm]
    have h := norm_le_pi_norm (fun j : Fin d => x j) i
    simpa only [Real.norm_eq_abs] using h
  have hnon : 0 ≤ dualNorm x := dualNorm_nonneg x
  calc
    (∑ i, (x i) ^ 2) = ∑ i, |x i| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ _ : Fin d, dualNorm x ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [hcoord i, hnon, abs_nonneg (x i)]
    _ = (d : ℝ) * dualNorm x ^ 2 := by simp [Finset.sum_const]

lemma dualNorm_sq_le_norm_sq {d : ℕ} (x : Vector d) :
    dualNorm x ^ 2 ≤ ‖x‖ ^ 2 := by
  have hcoord (i : Fin d) : |x i| ≤ ‖x‖ := by
    have hsingle : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    calc
      |x i| = Real.sqrt ((x i) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (∑ j : Fin d, (x j) ^ 2) := Real.sqrt_le_sqrt hsingle
      _ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
  have hsup : dualNorm x ≤ ‖x‖ := by
    dsimp [dualNorm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i => by
      simpa only [Real.norm_eq_abs] using hcoord i)
  exact sq_le_sq' (by linarith [dualNorm_nonneg x, norm_nonneg x]) hsup

lemma medianCenter_second_moment {d k : ℕ} (v : Fin k → Vector d)
    (good : Finset (Fin k)) (μ : Vector d)
    (hgood : 3 * good.card > 2 * k) :
    ‖medianCenter (List.ofFn v) - μ‖ ^ 2 ≤
      (4 * d) * (∑ i ∈ good, ‖v i - μ‖ ^ 2) / good.card := by
  classical
  let g := good.card
  let S := ∑ i ∈ good, dualNorm (v i - μ) ^ 2
  have hgle : g ≤ k := by
    dsimp [g]
    simpa using Finset.card_le_univ good
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    omega
  have hgpos : 0 < g := by omega
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let r : ℝ := 2 * Real.sqrt (S / g)
  have hrnonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr2 : r ^ 2 = 4 * S / g := by
    calc
      r ^ 2 = 4 * (Real.sqrt (S / g)) ^ 2 := by dsimp [r]; ring
      _ = 4 * (S / g) := by rw [Real.sq_sqrt (by positivity)]
      _ = 4 * S / g := by ring
  let bad : Fin k → Bool := fun i => decide (i ∉ good ∨ r < dualNorm (v i - μ))
  have hgoodbad : ∀ i, ¬ bad i → dualNorm (v i - μ) ≤ r := by
    intro i hi
    by_contra hle
    have hlt : r < dualNorm (v i - μ) := lt_of_not_ge hle
    have : bad i = true := by
      dsimp [bad]
      exact decide_eq_true (Or.inr hlt)
    simp [this] at hi
  have hcount : (∑ i, if bad i then (1 : ℝ) else 0) < (k : ℝ) / 2 := by
    let outside := Finset.univ.filter fun i => i ∈ good ∧ r < dualNorm (v i - μ)
    have hbad_set : Finset.univ.filter (fun i => bad i = true) =
        (Finset.univ \ good) ∪ outside := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, outside]
      constructor
      · intro h
        by_cases hg : i ∈ good
        · exact Or.inr ⟨hg, by simpa [bad, hg] using h⟩
        · exact Or.inl hg
      · rintro (h | ⟨hg, hr⟩)
        · simp [bad, h]
        · simp [bad, hg, hr]
    have hdisj : Disjoint (Finset.univ \ good) outside := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hi hj.1
    have hbad_card : (Finset.univ.filter (fun i => bad i = true)).card =
        (k - g) + outside.card := by
      rw [hbad_set, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff]
      simp [g]
    have hsum : (∑ i, if bad i then (1 : ℝ) else 0) =
        (((k - g) + outside.card : ℕ) : ℝ) := by
      rw [Finset.sum_boole, hbad_card]
    have houtside : (4 * (outside.card : ℝ)) ≤ (g : ℝ) := by
      have hsum_out : (∑ i ∈ outside, dualNorm (v i - μ) ^ 2) ≤ S := by
        dsimp [S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (by
          intro i hi
          simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi.1) (by intro i _ _; exact sq_nonneg _)
      have hSbound : (outside.card : ℝ) * r ^ 2 ≤ ∑ i ∈ outside, dualNorm (v i - μ) ^ 2 := by
        calc
          (outside.card : ℝ) * r ^ 2 = ∑ i ∈ outside, r ^ 2 := by simp
          _ ≤ ∑ i ∈ outside, dualNorm (v i - μ) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hlt := hi.2
            nlinarith [sq_nonneg (dualNorm (v i - μ)), sq_nonneg r]
      rw [hr2] at hSbound
      have hSbound' : (outside.card : ℝ) * (4 * S / g) ≤ S := hSbound.trans hsum_out
      have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
      by_cases hS0 : S = 0
      · have hout0 : outside.card = 0 := by
          by_contra hc
          have hcpos : 0 < outside.card := Nat.pos_of_ne_zero hc
          have hpos : 0 < ∑ i ∈ outside, dualNorm (v i - μ) ^ 2 := by
            apply Finset.sum_pos
            · intro i hi
              simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hlt : r < dualNorm (v i - μ) := hi.2
              have hr0 : r = 0 := by
                dsimp [r]
                rw [hS0]
                simp
              rw [hr0] at hlt
              exact sq_pos_of_pos hlt
            · exact Finset.card_pos.mp hcpos
          have hle : (∑ i ∈ outside, dualNorm (v i - μ) ^ 2) ≤ 0 := by
            simpa [hS0] using hsum_out
          linarith
        simp [hout0]
      · have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hS0)
        have hmul : (outside.card : ℝ) * 4 ≤ g := by
          have h := hSbound'
          have hdiv : (outside.card : ℝ) * (4 * S / g) = ((outside.card : ℝ) * 4) * S / g := by ring
          rw [hdiv] at h
          have h2 := (div_le_iff₀ hgR).mp h
          nlinarith
        simpa [mul_comm] using hmul
    have hbad_eq_real : (∑ i, if bad i then (1 : ℝ) else 0) =
        ((k - g : ℕ) : ℝ) + (outside.card : ℝ) := by
      rw [hsum]
      push_cast
      ring
    have hkg : ((k - g : ℕ) : ℝ) = (k : ℝ) - (g : ℝ) := by
      rw [Nat.cast_sub hgle]
    have hg4 : (outside.card : ℝ) ≤ (g : ℝ) / 4 := by nlinarith
    have hstrict : ((k : ℝ) - 3 * (g : ℝ) / 4) < (k : ℝ) / 2 := by
      have : (3 : ℝ) * g > 2 * k := by exact_mod_cast hgood
      nlinarith
    rw [hbad_eq_real, hkg]
    nlinarith
  have hm := medianCenter_of_bad_count v bad μ r hrnonneg hgoodbad hcount
  have hnorm : ‖medianCenter (List.ofFn v) - μ‖ ^ 2 ≤
      (d : ℝ) * dualNorm (medianCenter (List.ofFn v) - μ) ^ 2 :=
    euclidean_sq_le_card_mul_dualNorm_sq _
  have hdual_sq : dualNorm (medianCenter (List.ofFn v) - μ) ^ 2 ≤ r ^ 2 := by
    simpa [pow_two] using mul_self_le_mul_self
      (dualNorm_nonneg (medianCenter (List.ofFn v) - μ)) hm
  have hSle : S ≤ ∑ i ∈ good, ‖v i - μ‖ ^ 2 := by
    dsimp [S]
    apply Finset.sum_le_sum
    intro i _
    have h := dualNorm_sq_le_norm_sq (v i - μ)
    exact h
  calc
    ‖medianCenter (List.ofFn v) - μ‖ ^ 2
        ≤ (d : ℝ) * dualNorm (medianCenter (List.ofFn v) - μ) ^ 2 := hnorm
    _ ≤ (d : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_left hdual_sq (by positivity)
    _ = (d : ℝ) * (4 * S / g) := by rw [hr2]
    _ = (4 * d) * S / g := by ring
    _ ≤ (4 * d) * (∑ i ∈ good, ‖v i - μ‖ ^ 2) / g := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hSle (by positivity)

end LongTails.Proofs.ByzantineMedianGroupSgdCore
