import LongTails.Proofs.PointwiseSaddleBudget

namespace LongTails.Proofs.BarrierSaddleTuning

open LongTails.Setups.PointwiseSaddle LongTails.Algorithms.PointwiseSaddle
open PointwiseSaddleEscape PointwiseSaddleBudget

variable {p : Params}

noncomputable def freq (p : Params) : ℝ := scale p / 2 ^ 84
noncomputable def amp (p : Params) : ℝ := 16 * p.δ / freq p ^ 2
noncomputable def wall (p : Params) (m : ℕ) : ℝ :=
  2 ^ 120 * ((m + 1 : ℕ) + p.ε * scale p / p.δ)

lemma freq_pos (hp : positive p) : 0 < freq p := div_pos (scale_pos hp) (by norm_num)
lemma amp_pos (hp : positive p) : 0 < amp p :=
  div_pos (mul_pos (by norm_num) hp.2.2.2.2.2) (pow_pos (freq_pos hp) _)

lemma product (hp : positive p) : amp p * freq p ^ 2 = 16 * p.δ :=
  div_mul_cancel₀ _ (pow_pos (freq_pos hp) 2).ne'

lemma scaling (hp : positive p) :
    2 ^ 71 * amp p * freq p ^ 3 ≤ p.L₀ ∨ 2 ^ 73 * freq p ^ 2 ≤ p.L₁ := by
  have hd := hp.2.2.2.2.2
  have hm := scale_pos hp
  rcases le_total (Real.sqrt p.L₁) (p.L₀ / p.δ) with h | h
  · left
    have hs : scale p * p.δ ≤ 2 * p.L₀ := by
      have hb : scale p ≤ 2 * (p.L₀ / p.δ) := by unfold scale; linarith
      rw [← mul_div_assoc] at hb
      exact (le_div_iff₀ hd).mp hb
    calc
      _ = 2 ^ 71 * (amp p * freq p ^ 2) * freq p := by ring
      _ = 2 ^ 71 * (16 * p.δ) * (scale p / 2 ^ 84) := by rw [product hp]; rfl
      _ ≤ _ := by linarith [hp.1]
  · right
    have hs : scale p ≤ 2 * Real.sqrt p.L₁ := by unfold scale; linarith
    have hh := pow_le_pow_left₀ hm.le hs 2
    rw [mul_pow, Real.sq_sqrt hp.2.1] at hh
    rw [freq, div_pow]
    linarith [hp.2.1]

lemma ratio_positive (hp : positive p) : 0 < p.ε * scale p / p.δ :=
  div_pos (mul_pos hp.2.2.2.2.1 (scale_pos hp)) hp.2.2.2.2.2

lemma wall_large (hp : positive p) (m : ℕ) : 2 ^ 120 * (m + 1 : ℕ) ≤ wall p m := by
  unfold wall
  linarith [ratio_positive hp]

lemma wall_pos (hp : positive p) (m : ℕ) : 0 < wall p m :=
  lt_of_lt_of_le (by positivity) (wall_large hp m)

lemma outside_scale (hp : positive p) (m : ℕ) :
    16 * p.ε ≤ amp p * freq p * (wall p m / 2) := by
  have hd := hp.2.2.2.2.2
  have hh : p.ε * scale p / p.δ ≤ wall p m / 2 := by
    unfold wall
    linarith [ratio_positive hp, Nat.cast_nonneg (α := ℝ) (m + 1)]
  apply le_of_mul_le_mul_right _ (freq_pos hp)
  have h := (div_le_iff₀ hd).mp hh
  have h' : p.ε * freq p ≤ wall p m / 2 * p.δ := by
    unfold freq
    linarith [mul_pos hp.2.2.2.2.1 (scale_pos hp)]
  calc
    _ ≤ 16 * p.δ * (wall p m / 2) := by linarith
    _ = _ := by rw [← product hp]; ring

lemma gap_cost (hp : positive p) {T : ℕ} (ht : 0 < T)
    (hb : (T : ℝ) * 2 ^ 190 ≤ curvatureCost p) :
    amp p * (2048 * ((T + 1 + 1 : ℕ) : ℝ)) ≤ p.Δ := by
  have hd := hp.2.2.2.2.2
  have hm := scale_pos hp
  have hf := freq_pos hp
  unfold curvatureCost at hb
  have h := (le_div_iff₀ hd).mp hb
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have htδ := mul_le_mul_of_nonneg_right ht' hd.le
  apply le_of_mul_le_mul_right _ (pow_pos hf 2)
  rw [mul_right_comm, product hp, freq, div_pow]
  push_cast
  linarith [mul_pos (show (0 : ℝ) < T by linarith) hd]

noncomputable def envelope (p : Params) : ℝ :=
  1 + gradientCost p + curvatureCost p + p.ε * scale p / p.δ

lemma envelope_ge (hp : positive p) : 1 ≤ envelope p := by
  unfold envelope
  linarith [gradient_pos hp,curvature_pos hp,ratio_positive hp]

lemma dim (hp : spec.valid p) : 2 ^ 252 * envelope p ^ 4 ≤ (p.d : ℝ) := hp.2

lemma dim_pos (hp : spec.valid p) : (0 : ℝ) < p.d := by
  have hh := envelope_ge hp.1
  exact lt_of_lt_of_le (by positivity) (dim hp)

set_option maxRecDepth 4000 in
lemma gradient_dim (hp : spec.valid p) :
    2 ^ 140 * (1 + (⌈gradientCost p⌉₊ : ℝ)) ^ 4 ≤ (p.d : ℝ) := by
  have h : 1 + (⌈gradientCost p⌉₊ : ℝ) ≤ 2 * envelope p := by
    have hc := Nat.ceil_lt_add_one (gradient_pos hp.1).le
    unfold envelope
    linarith [gradient_pos hp.1, curvature_pos hp.1, ratio_positive hp.1]
  have hh := pow_le_pow_left₀ (by positivity) h 4
  rw [mul_pow] at hh
  linarith [dim hp, pow_nonneg (show 0 ≤ envelope p by linarith [envelope_ge hp.1]) 4]

set_option maxRecDepth 4000 in
lemma dimension_cost (hp : spec.valid p) {T : ℕ} (hb : (T : ℝ) * 2 ^ 190 ≤ curvatureCost p) :
    (p.d : ℝ) / 2 + ((T + 1 + 1 : ℕ) : ℝ) ≤ p.d ∧
    64 * (T + 1 : ℕ) * (T + 1 + 1 : ℕ) * wall p (T + 1) ^ 2 ≤ (p.d : ℝ) / 2 := by
  have he := envelope_ge hp.1
  have he' : 0 < envelope p := by linarith
  have ht : (T : ℝ) ≤ curvatureCost p := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have h : ((T + 1 : ℕ) : ℝ) ≤ envelope p := by
    unfold envelope
    push_cast
    linarith [gradient_pos hp.1,ratio_positive hp.1]
  have h' : ((T + 1 + 1 : ℕ) : ℝ) + p.ε * scale p / p.δ ≤ 2 * envelope p := by
    unfold envelope
    push_cast
    linarith [gradient_pos hp.1,ratio_positive hp.1,curvature_pos hp.1]
  have h'' : ((T + 1 + 1 : ℕ) : ℝ) ≤ 2 * envelope p := by linarith [ratio_positive hp.1]
  have hw : wall p (T + 1) ≤ 2 ^ 121 * envelope p := by unfold wall; linarith
  have hn := dim hp
  constructor
  · linarith [le_self_pow₀ he (by norm_num : 4 ≠ 0)]
  · have hr := wall_pos hp.1 (T + 1)
    calc
      _ ≤ 64 * envelope p * (2 * envelope p) * (2 ^ 121 * envelope p) ^ 2 := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 64))
          h'' (by positivity) (by positivity)) (pow_le_pow_left₀ hr.le hw 2) (by positivity) (by positivity)
      _ ≤ _ := by linarith [pow_pos he' 4]

end LongTails.Proofs.BarrierSaddleTuning
