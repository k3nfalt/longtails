import LongTails.Algorithms.StrongGrowthConfidence

namespace LongTails.Proofs.StrongGrowthBudget

open LongTails.Setups.StrongGrowthConfidence LongTails.Algorithms.StrongGrowthConfidence

lemma schedule_size {q : Params} (hv : spec.valid q) :
    4096 ≤ (schedule q).n ∧
    4096 ^ 2 * q.L * q.Δ ≤ ((schedule q).n : ℝ) ^ 2 * q.ε ^ 2 ∧
    ((schedule q).n : ℝ) ≤ 8192 * Real.sqrt (q.L * q.Δ / q.ε ^ 2) := by
  obtain ⟨-, -, he, -, -, hT⟩ := hv
  let T := q.L * q.Δ / q.ε ^ 2
  have h₁ : 1 ≤ T := (one_le_div (by positivity)).mpr hT
  have ht : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt h₁
  have hn : ((schedule q).n : ℝ) = ⌈4096 * Real.sqrt T⌉₊ + (1 : ℝ) := by
    simp [schedule, T]
  have ha : 4096 * Real.sqrt T ≤ (schedule q).n := by
    rw [hn]
    linarith [Nat.le_ceil (4096 * Real.sqrt T)]
  refine ⟨by exact_mod_cast (show (4096 : ℝ) ≤ (schedule q).n by linarith), ?_, ?_⟩
  · have hs := pow_le_pow_left₀ (by positivity) ha 2
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ T)] at hs
    unfold T at hs
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hs
    linarith
  · rw [hn]
    change _ ≤ 8192 * Real.sqrt T
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4096 * Real.sqrt T by positivity)]

lemma cost_bound {q : Params} (hv : spec.valid q) :
    (schedule q).cost ≤
      ⌈2 ^ 88 * ((1 + q.B) * (q.L * q.Δ / q.ε ^ 2) +
        Real.sqrt (q.L * q.Δ / q.ε ^ 2) * Real.log (16 / q.δ) / Real.log (1 + 1 / q.B))⌉₊ := by
  obtain ⟨hn, -, hn'⟩ := schedule_size hv
  obtain ⟨-, hb, he, hd, hd', hT⟩ := hv
  let s := schedule q
  let T := q.L * q.Δ / q.ε ^ 2
  let r := Real.sqrt T
  let ℓ := Real.log (16 / q.δ)
  let D := Real.log (1 + 1 / q.B)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg ((one_le_div hd).mpr (by linarith))
  have hD : 0 ≤ D := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₁ : 1 ≤ T := (one_le_div (by positivity)).mpr hT
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = T := Real.sq_sqrt (by linarith)
  have hn0 : (0 : ℝ) < s.n := by exact_mod_cast s.hn
  have hA : (s.b : ℝ) ≤ 2 ^ 30 * (1 + q.B) := by
    change ((1 + ⌈2 ^ 30 * q.B⌉₊ : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 ^ 30 * q.B)]
  have hJ : (s.k : ℝ) ≤ 2 ^ 26 * (2 + ℓ / (s.n * (1 + q.B) * D)) := by
    change ((2 ^ 26 * (1 + ⌈ℓ / (s.n * (1 + q.B) * D)⌉₊) : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ℓ / (s.n * (1 + q.B) * D))]
  have hC : (s.cost : ℝ) = 4 * (s.n : ℝ) ^ 2 * s.k * s.b := by
    unfold Schedule.cost Schedule.test Schedule.train Schedule.width Schedule.rounds Schedule.size
    push_cast
    ring
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  change (s.cost : ℝ) ≤ 2 ^ 88 * ((1 + q.B) * T + r * ℓ / D)
  rw [hC]
  have hnr : (s.n : ℝ) ≤ 8192 * r := hn'
  have hq : (s.n : ℝ) ^ 2 ≤ 8192 ^ 2 * T := by
    simpa only [mul_pow, hr2] using pow_le_pow_left₀ (Nat.cast_nonneg _) hnr 2
  calc
    _ ≤ 4 * (s.n : ℝ) ^ 2 * (2 ^ 26 * (2 + ℓ / (s.n * (1 + q.B) * D))) *
        (2 ^ 30 * (1 + q.B)) := by gcongr
    _ = 2 ^ 59 * ((1 + q.B) * (s.n : ℝ) ^ 2) + 2 ^ 58 * (s.n * ℓ / D) := by
      by_cases h : D = 0
      · rw [h, mul_zero, div_zero, div_zero]
        ring
      field_simp
      ring
    _ ≤ _ := by
      have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1 + q.B by positivity)
      have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnr hℓ) hD
      rw [mul_assoc, mul_div_assoc 8192] at h₃
      nlinarith only [h₂, h₃, show 0 ≤ (1 + q.B) * T by positivity, show 0 ≤ r * ℓ / D by positivity]

end LongTails.Proofs.StrongGrowthBudget
