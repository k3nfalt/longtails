import LongTails.Proofs.PointwiseSospComplexity
import LongTails.Proofs.RelativeHessianTuning
set_option exponentiation.threshold 1024


namespace LongTails.Proofs.PointwiseSospTuning

open LongTails.Setups.PointwiseHessianSosp LongTails.Algorithms.PointwiseHessianSosp
open PointwiseSospComplexity PointwiseSospEscape
open RelativeHessianTuning (edges)

variable {p : Params} {b : ℕ}

noncomputable def frequency (p : Params) : ℝ := scale p / (2 ^ 200 * p.δ)
noncomputable def amplitude (p : Params) : ℝ := 4 * p.δ / frequency p ^ 2
noncomputable def offset (p : Params) : ℝ := p.ε * scale p / p.δ ^ 2
noncomputable def cutoff (p : Params) (b : ℕ) : ℝ :=
  2 ^ 170 * ((edges b + 1 : ℕ) + offset p)

lemma frequency_pos (hp : regular p) : 0 < frequency p :=
  div_pos (scale_pos hp) (mul_pos (by norm_num) hp.2.2.2.2.2)

lemma amplitude_pos (hp : regular p) : 0 < amplitude p :=
  div_pos (mul_pos (by norm_num) hp.2.2.2.2.2) (sq_pos_of_pos (frequency_pos hp))

lemma offset_pos (hp : regular p) : 0 < offset p :=
  div_pos (mul_pos hp.2.2.2.2.1 (scale_pos hp)) (sq_pos_of_pos hp.2.2.2.2.2)

lemma cutoff_ge (hp : regular p) : 2 ^ 170 * (edges b + 1 : ℕ) ≤ cutoff p b :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (offset_pos hp).le) (by norm_num)

lemma product (hp : regular p) : amplitude p * frequency p ^ 2 = 4 * p.δ :=
  div_mul_cancel₀ _ (sq_pos_of_pos (frequency_pos hp)).ne'

lemma sizes (hp : regular p) :
    2 ^ 154 * amplitude p * frequency p ^ 3 ≤ p.L₀ ∨ 2 ^ 160 * frequency p ^ 2 ≤ p.L₁ := by
  have hd := hp.2.2.2.2.2
  have h : 2 ^ 200 * p.δ * frequency p = scale p :=
    mul_div_cancel₀ _ (mul_pos (by norm_num) hd).ne'
  rcases le_total (Real.sqrt p.L₁ * p.δ) p.L₀ with h' | h'
  · left
    have ht : scale p ≤ 2 * p.L₀ := by unfold scale; linarith
    linarith only [hp.1, ht, h, congrArg (· * frequency p) (product hp)]
  right
  have ht : scale p ≤ 2 * Real.sqrt p.L₁ * p.δ := by unfold scale; linarith
  have hβ : 2 ^ 199 * frequency p ≤ Real.sqrt p.L₁ := by
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) (frequency_pos hp).le) hβ 2
  rw [Real.sq_sqrt hp.2.1] at hs
  linarith only [hs, sq_nonneg (frequency p)]

lemma far (hp : regular p) : 4 * p.ε ≤ amplitude p * frequency p * (cutoff p b / 2) := by
  have hd := hp.2.2.2.2.2
  have ho := offset_pos hp
  have ho' : 2 ^ 200 * p.ε * frequency p = p.δ * offset p := by
    unfold frequency offset
    field_simp
  apply (mul_le_mul_iff_left₀ (frequency_pos hp)).mp
  rw [show amplitude p * frequency p * (cutoff p b / 2) * frequency p =
    amplitude p * frequency p ^ 2 * (cutoff p b / 2) by ring, product hp]
  unfold cutoff
  linarith only [ho', mul_nonneg hd.le ho.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (edges b + 1))]

lemma count (hp : regular p) (hb : b < ⌊p.Δ * rate p / 2 ^ 500⌋₊ + 1) :
    2 ^ 500 * (b : ℝ) ≤ p.Δ * rate p := by
  have h := Nat.floor_le (div_nonneg (mul_pos hp.2.2.2.1 (rate_pos hp)).le
    (by norm_num : (0 : ℝ) ≤ 2 ^ 500))
  have hc : (b : ℝ) ≤ ⌊p.Δ * rate p / 2 ^ 500⌋₊ :=
    by exact_mod_cast Nat.le_of_lt_succ hb
  linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 500)).mp (hc.trans h)]

lemma gap_budget (hp : regular p) (hb : 2 ^ 500 * (b : ℝ) ≤ p.Δ * rate p) (hb' : 1 ≤ b)
    (he : rate p = scale p ^ 2 / p.δ ^ 3) :
    amplitude p * (2 ^ 77 * (edges b + 1 : ℕ)) ≤ p.Δ := by
  have hd := hp.2.2.2.2.2
  have hs := scale_pos hp
  have heq : amplitude p * (p.Δ * rate p) = 2 ^ 402 * p.Δ := by
    rw [he]
    unfold amplitude frequency
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left hb (amplitude_pos hp).le
  rw [heq] at h
  have h₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb'
  unfold edges
  push_cast
  linarith only [h, mul_le_mul_of_nonneg_left h₁ (amplitude_pos hp).le, hp.2.2.2.1]

lemma dimension (hp : spec.valid p) (hb : 2 ^ 500 * (b : ℝ) ≤ p.Δ * rate p) (hb' : 1 ≤ b) :
    0 < (p.d : ℝ) / 2 ∧ (p.d : ℝ) / 2 + (edges b + 1 : ℕ) ≤ p.d ∧
    4 * (b + 1 : ℕ) * (edges b + 1 : ℕ) *
      ((2 * cutoff p b) ^ 2 / (1 / 20) ^ 2) ≤ (p.d : ℝ) / 2 := by
  let K := 1 + ⌈p.Δ * rate p + offset p⌉₊
  have hd : (2 : ℝ) ^ 400 * (K : ℝ) ^ 4 ≤ p.d := by
    have h : 2 ^ 400 * K ^ 4 ≤ p.d := hp.2
    exact_mod_cast h
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by unfold K; omega)
  have hK' : (K : ℝ) ≤ (K : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have hN : ((edges b + 1 : ℕ) : ℝ) + offset p ≤ K := by
    have h₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb'
    unfold edges K
    push_cast
    linarith [Nat.le_ceil (p.Δ * rate p + offset p)]
  have hN' : ((edges b + 1 : ℕ) : ℝ) ≤ K := by linarith [offset_pos hp.1]
  have hbK : ((b + 1 : ℕ) : ℝ) ≤ K :=
    le_trans (Nat.cast_le.mpr (show b + 1 ≤ edges b + 1 by unfold edges; omega)) hN'
  have hR : cutoff p b ≤ 2 ^ 170 * (K : ℝ) :=
    mul_le_mul_of_nonneg_left hN (by norm_num)
  have hr : 0 ≤ cutoff p b := le_trans (by positivity) (cutoff_ge hp.1)
  refine ⟨by linarith, by linarith, ?_⟩
  calc
    _ ≤ 4 * (K : ℝ) * K * ((2 * (2 ^ 170 * K)) ^ 2 / (1 / 20) ^ 2) := by gcongr
    _ = 6400 * 2 ^ 340 * (K : ℝ) ^ 4 := by ring
    _ ≤ _ := by linarith only [hd, pow_nonneg (Nat.cast_nonneg (α := ℝ) K) 4]

end LongTails.Proofs.PointwiseSospTuning
