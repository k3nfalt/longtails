import LongTails.Proofs.AgingChainHardLip
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainConstants

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainUpper
open LongTails.Proofs.AgingChainSpread LongTails.Proofs.AgingChainField
open LongTails.Proofs.AgingChainHard LongTails.Proofs.AgingChainHardLip
open LongTails.Proofs.EllSmoothChain (Chain)
open LongTails.Proofs.EllSmoothHard (Space)
open LongTails.Proofs.AbcHardFunction (sel)

lemma harmonic_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · have h := ih hpos
      rw [Finset.sum_range_succ]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
      have hl : Real.log ((N : ℝ) / ((N : ℝ) + 1)) ≤ (N : ℝ) / ((N : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hNr.ne' (by positivity)] at hl
      have e : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
        field_simp; ring
      rw [e] at hl
      push_cast
      linarith

lemma SS_le (N : ℕ) (hN : 1 ≤ N) : SS N ≤ 64 * (1 + Real.log N) := by
  have h := harmonic_le N hN
  have h2 : SS N ≤ ∑ j ∈ Finset.range N, 64 * (1 / ((j : ℝ) + 1)) := by
    unfold SS
    apply Finset.sum_le_sum
    intro j _
    rw [sc_sq]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have e : 64 * (1 / ((j : ℝ) + 1)) * ((63 + ((j : ℝ) + 1)) / 64) =
        (64 + (j : ℝ)) / ((j : ℝ) + 1) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  rw [← Finset.mul_sum] at h2
  linarith

lemma SS_le_self (N : ℕ) : SS N ≤ N := by
  unfold SS
  have h : ∑ j ∈ Finset.range N, 1 / sc (j + 1) ^ 2 ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have h1 := one_le_sc (m := j + 1) (by omega)
    rw [div_le_one (by positivity)]
    nlinarith
  simpa using h

lemma log_le_pred {N : ℕ} (hN : 1 ≤ N) : 1 + Real.log N ≤ N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.log_le_sub_one_of_pos hNr
  linarith

lemma P_ge_one (N : ℕ) (P : ℝ) (hP : 1 + Real.log N ≤ P) : 1 ≤ P := by
  have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  linarith

lemma X0q_le (N : ℕ) (P : ℝ) (hN : 1 ≤ N) (hP : 1 + Real.log N ≤ P) : (X0q N : ℝ) ≤ 178 * P := by
  have hP1 := P_ge_one N P hP
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 ≤ Real.log (4 * ((N : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have hceil : (⌈Real.log (4 * ((N : ℝ) + 1))⌉₊ : ℝ) < Real.log (4 * ((N : ℝ) + 1)) + 1 :=
    Nat.ceil_lt_add_one hx0
  have hlog : Real.log (4 * ((N : ℝ) + 1)) ≤ Real.log 8 + Real.log N := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  have h8 : Real.log 8 ≤ 21 / 10 := by
    have e : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [e, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  unfold X0q
  push_cast
  linarith

lemma Jn_le (N : ℕ) (P : ℝ) (hN : 1 ≤ N) (hP : 1 + Real.log N ≤ P) : (Jn N : ℝ) ≤ 5 / 2 * P := by
  have hP1 := P_ge_one N P hP
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast hpow
  have hl := Real.log_le_log (by positivity) hpowr
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNr
  have hk : (Nat.log 2 N : ℝ) ≤ 3 / 2 * Real.log N := by
    have hk0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
  unfold Jn
  push_cast
  linarith

lemma gsq_ge (N : ℕ) (P : ℝ) (hN : 1 ≤ N) (hP : 1 + Real.log N ≤ P) : 1 / (2 ^ 29 * P ^ 3) ≤ gsq N := by
  have hP1 := P_ge_one N P hP
  have hX := X0q_le N P hN hP
  have hJ := Jn_le N P hN hP
  have hS : SS N ≤ 64 * P := (SS_le N hN).trans (by linarith)
  have hXpos : (0 : ℝ) < X0q N := by
    have : 0 < X0q N := by unfold X0q; omega
    exact_mod_cast this
  have hJpos : (0 : ℝ) < Jn N := by
    have : 0 < Jn N := by unfold Jn; omega
    exact_mod_cast this
  have hSpos : 0 < SS N := lt_of_lt_of_le one_pos (AgingChainHeavy.SS_ge_one hN)
  unfold gsq
  apply le_min
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hP1 3]
  · rw [le_div_iff₀ hSpos]
    apply le_min
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (X0q N : ℝ) ^ 2 ≤ (178 * P) ^ 2 := pow_le_pow_left₀ hXpos.le hX 2
      have h2 : 256 * (X0q N : ℝ) ^ 2 * SS N ≤ 256 * (178 * P) ^ 2 * (64 * P) :=
        mul_le_mul (by linarith) hS hSpos.le (by positivity)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < P) 3]
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (Jn N : ℝ) ^ 2 ≤ (5 / 2 * P) ^ 2 := pow_le_pow_left₀ hJpos.le hJ 2
      have h2 : 4 * (Jn N : ℝ) ^ 2 * SS N ≤ 4 * (5 / 2 * P) ^ 2 * (64 * P) :=
        mul_le_mul (by linarith) hS hSpos.le (by positivity)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < P) 3]

noncomputable def Gam (N : ℕ) : ℝ := 16 / 5 * Real.sqrt (SS N)

lemma Gam_nonneg (N : ℕ) : 0 ≤ Gam N := by unfold Gam; positivity

lemma Gam_sq (N : ℕ) : (16 / 5) ^ 2 * SS N = Gam N ^ 2 := by
  unfold Gam
  rw [mul_pow, Real.sq_sqrt (SS_nonneg N)]

lemma Gam_le_sqrt (N : ℕ) (P : ℝ) (hN : 1 ≤ N) (hP : 1 + Real.log N ≤ P) :
    Gam N ≤ 128 / 5 * Real.sqrt P := by
  have hS : SS N ≤ 64 * P := (SS_le N hN).trans (by linarith)
  unfold Gam
  have h1 : Real.sqrt (SS N) ≤ Real.sqrt (64 * P) := Real.sqrt_le_sqrt hS
  have h2 : Real.sqrt (64 * P) = 8 * Real.sqrt P := by
    rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h2] at h1
  linarith

lemma Gam_le_self (N : ℕ) (hN : 1 ≤ N) : Gam N ≤ 16 / 5 * N := by
  unfold Gam
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.sqrt (SS N) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt ((SS_le_self N).trans (by nlinarith))
  rw [Real.sqrt_sq (by linarith)] at h1
  linarith

noncomputable def Gf (N : ℕ) : ℝ := 8 * (140 + Gam N) + 1

noncomputable def Lf (N : ℕ) : ℝ :=
  48 * (4449 + 280 * Gam N + Gam N ^ 2 + (140 + Gam N) ^ 2) + 256

noncomputable def Rad (N : ℕ) : ℝ := 2 ^ 24 * (N : ℝ) ^ 3

lemma Rad_pos {N : ℕ} (hN : 1 ≤ N) : 0 < Rad N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Rad; positivity

lemma Gf_le (N : ℕ) (P : ℝ) (hN : 1 ≤ N) (hP : 1 + Real.log N ≤ P) :
    Gf N + 36 ≤ 2 ^ 11 * Real.sqrt P := by
  have hP1 := P_ge_one N P hP
  have hG := Gam_le_sqrt N P hN hP
  have hs : 1 ≤ Real.sqrt P := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hP1
  unfold Gf
  nlinarith

lemma Lf_le (N : ℕ) (P : ℝ) (hN : 1 ≤ N) (hP : 1 + Real.log N ≤ P) :
    Lf N + 1 ≤ 2 ^ 21 * P := by
  have hP1 := P_ge_one N P hP
  have hG := Gam_le_sqrt N P hN hP
  have hG0 := Gam_nonneg N
  have hs : 1 ≤ Real.sqrt P := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hP1
  have hsP : Real.sqrt P ≤ P := by
    have h := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ P)
    nlinarith
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt (by linarith)
  have hG1 : Gam N ≤ 128 / 5 * P := by linarith
  have hG2 : Gam N ^ 2 ≤ (128 / 5) ^ 2 * P := by
    have := pow_le_pow_left₀ hG0 hG 2
    rw [mul_pow, hsq] at this
    exact this
  unfold Lf
  nlinarith

end LongTails.Proofs.AgingChainConstants
