import LongTails.Proofs.DuelingBinaryTesting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open LongTails.Proofs.DuelingBinaryTesting

namespace LongTails.Proofs.PreferenceTranscriptBound

lemma log_mix_lower {m A B : ℝ} (hm : |m| ≤ 1/2) (hA : 0 < A) (hB : 0 < B) :
    (Real.log A + Real.log B)/2 - m ^ 2 ≤ Real.log (mix ((1+m)/2) A B) := by
  obtain ⟨hm', hm''⟩ := abs_le.mp hm
  have h2 : m ^ 2 ≤ 1/2 := by
    have h := mul_nonneg (by linarith : 0 ≤ 1/2-m) (by linarith : 0 ≤ 1/2+m)
    nlinarith only [h]
  have hpos : 0 < 1-m^2 := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : 1/(1-m^2) ≤ 1+2*m^2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith only [mul_nonneg (sq_nonneg m) (by linarith : 0 ≤ 1-2*m^2)]
  rw [one_div] at hinv
  have hmix : 0 < mix ((1+m)/2) A B := by
    unfold mix
    exact add_pos (mul_pos (by linarith) hA) (mul_pos (by linarith) hB)
  have hsq : (1-m^2)*A*B ≤ (mix ((1+m)/2) A B)^2 := by
    unfold mix
    nlinarith only [sq_nonneg (((1+m)/2)*A-((1-m)/2)*B)]
  have hlog := Real.log_le_log (mul_pos (mul_pos hpos hA) hB) hsq
  rw [Real.log_mul (mul_pos hpos hA).ne' hB.ne', Real.log_mul hpos.ne' hA.ne', Real.log_pow] at hlog
  linarith only [hl, hinv, hlog]

noncomputable def discrepancy {S : Type*} (step : S → Bool → S) (m : S → ℝ)
    (test : S → Bool) (η : ℝ) (n : ℕ) (s : S) : ℝ :=
  η * acceptance step (fun _ => 1/2) test n s -
    Real.log (1 + (Real.exp η - 1) * acceptance step (fun x => (1+m x)/2) test n s)

lemma discrepancy_bound {S Θ : Type*} [Fintype Θ] (step : S → Bool → S)
    (m : Θ → S → ℝ) (test : Θ → S → Bool) {η K : ℝ} (hη : 0 ≤ η)
    (hm : ∀ θ s, |m θ s| ≤ 1/2) (hK : ∀ s, ∑ θ, (m θ s) ^ 2 ≤ K)
    (n : ℕ) (s : S) : ∑ θ, discrepancy step (m θ) (test θ) η n s ≤ n*K := by
  have hpos (θ : Θ) (x : S) (j : ℕ) :
      0 < 1 + (Real.exp η - 1) * acceptance step (fun z => (1+m θ z)/2) (test θ) j x := by
    have hr (a : S) : (1+m θ a)/2 ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hm θ a)
      exact ⟨by linarith, by linarith⟩
    have ha := (acceptance_mem step _ (test θ) hr j x).1
    have he := (Real.one_le_exp_iff.mpr hη)
    linarith only [mul_nonneg (sub_nonneg.mpr he) ha]
  induction n generalizing s with
  | zero =>
    have h θ : discrepancy step (m θ) (test θ) η 0 s = 0 := by
      cases h : test θ s <;> simp [discrepancy, acceptance, h]
    simp [h]
  | succ n ih =>
    have h θ : discrepancy step (m θ) (test θ) η (n+1) s ≤
        (discrepancy step (m θ) (test θ) η n (step s true) +
         discrepancy step (m θ) (test θ) η n (step s false))/2 + (m θ s)^2 := by
      have hl := log_mix_lower (hm θ s) (hpos θ (step s true) n) (hpos θ (step s false) n)
      have he (a b c t : ℝ) : 1+t*mix c a b = mix c (1+t*a) (1+t*b) := by unfold mix; ring
      unfold discrepancy
      rw [acceptance, acceptance, he]
      unfold mix at hl ⊢
      linarith only [hl]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun θ _ => h θ)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hs
    push_cast
    linarith only [hs, ih (step s true), ih (step s false), hK s]

lemma uniform_test_bound {S Θ : Type*} [Fintype Θ] (step : S → Bool → S) (test : Θ → S → Bool)
    {q : ℝ} (h : ∀ s, q ≤ ∑ θ, if test θ s then (1:ℝ) else 0) (n : ℕ) (s : S) :
    q ≤ ∑ θ, acceptance step (fun _ => 1/2) (test θ) n s := by
  induction n generalizing s with
  | zero => exact h _
  | succ n ih =>
    simp only [acceptance, mix, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [ih (step s true), ih (step s false)]

lemma failure_cost {S Θ : Type*} [Fintype Θ] (step : S → Bool → S) (m : Θ → S → ℝ)
    (test : Θ → S → Bool) {q η K : ℝ} (hη : 0 ≤ η)
    (hm : ∀ θ s, |m θ s| ≤ 1/2) (hK : ∀ s, ∑ θ, (m θ s)^2 ≤ K)
    (hq : ∀ s, q ≤ ∑ θ, if test θ s then (1:ℝ) else 0) (n : ℕ) (s : S) :
    η * q ≤ (Real.exp η - 1) *
      (∑ θ, acceptance step (fun z => (1+m θ z)/2) (test θ) n s) + n*K := by
  have hd := discrepancy_bound step m test hη hm hK n s
  have hh (θ : Θ) : Real.log (1 + (Real.exp η - 1) *
      acceptance step (fun z => (1+m θ z)/2) (test θ) n s) ≤
      (Real.exp η - 1) * acceptance step (fun z => (1+m θ z)/2) (test θ) n s := by
    have hr (a : S) : (1+m θ a)/2 ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hm θ a)
      exact ⟨by linarith, by linarith⟩
    have h0 := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hη))
      (acceptance_mem step _ (test θ) hr n s).1
    linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (Real.exp η - 1) *
      acceptance step (fun z => (1+m θ z)/2) (test θ) n s)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun θ _ => hh θ)
  simp only [discrepancy, Finset.sum_sub_distrib, ← Finset.mul_sum] at hd hsum
  linarith only [hd, hsum, mul_le_mul_of_nonneg_left (uniform_test_bound step test hq n s) hη]

end LongTails.Proofs.PreferenceTranscriptBound
