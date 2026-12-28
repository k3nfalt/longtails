import LongTails.Proofs.PrecisionBlocks

open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

variable {p : Params} (m : Model p)

include m

lemma width_sq (h : p.Δ ≤ p.η) : scale p p.Δ ≤ width p ^ 2 := by
  have he := m.he
  unfold width
  rw [min_eq_right h]
  have hs := Real.sqrt_nonneg (p.L * p.Δ)
  have hsq := Real.sq_sqrt (mul_nonneg m.hL.le m.hd)
  unfold scale
  field_simp
  nlinarith

lemma width_bound : width p ≤ 2 + scale p p.Δ := by
  let a := Real.sqrt (p.L * min p.η p.Δ) / p.ε
  have h : a ^ 2 ≤ scale p p.Δ := by
    unfold a scale
    rw [div_pow, Real.sq_sqrt (mul_nonneg m.hL.le (le_min m.hv m.hd))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) m.hL.le)
      (sq_nonneg _)
  change 1 + a ≤ _
  nlinarith [sq_nonneg (a - 1)]

lemma ratio_bounds : 0 < ratio p ∧ ratio p ≤ 1 ∧ ratio p * p.k ≤ width p := by
  have hw : 0 < width p := by linarith [m.width_ge]
  unfold ratio
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by simp), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

def Free (t e : ℕ) (x : Space p.d) :=
  p.Δ < p.η ∧ m.F x ≤ scale p p.Δ - ratio p * t / 32 + 8 * width p * ratio p * e

lemma free_step (t e b : ℕ) (x u : Space p.d) (he : e ≤ p.k)
    (hu : 3 * p.ε / 4 < ‖u‖) (hc : b = 0 → u = m.g x) (hi : Free m t e x) :
    Free m (t + 1) (e + b) (move p (ratio p) x u) := by
  obtain ⟨hr, hr', hk⟩ := ratio_bounds m
  obtain ⟨_, hd, hg⟩ := m.step x u hu _ hr hr'
  obtain ⟨h, hcost⟩ := hi
  have hw := m.width_ge
  refine ⟨h, ?_⟩
  push_cast
  by_cases hb : b = 0
  · rw [hb, Nat.cast_zero]
    nlinarith [hg (hc hb), mul_nonneg hr.le (m.Gpos x)]
  have he' : ratio p * e ≤ width p :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast he) hr.le).trans hk
  have hx : m.F x ≤ 9 * width p ^ 2 := by
    nlinarith [width_sq m h.le, mul_le_mul_of_nonneg_left he' (show 0 ≤ width p by linarith),
      mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) t)]
  have hG : m.G x ≤ 5 * width p := by nlinarith [m.self x]
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ha : (1 + m.G x) / 4 + 1 / 32 ≤ 8 * width p * b := by
    nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ width p by linarith)]
  linarith [mul_le_mul_of_nonneg_left ha hr.le]

lemma free_time (t e : ℕ) (x : Space p.d) (he : e ≤ p.k) (hi : Free m t e x) :
    (t : ℝ) ≤ 32 * scale p p.Δ + 288 * width p * p.k := by
  obtain ⟨h, hx⟩ := hi
  have hw := m.width_ge
  have he' : (e : ℝ) ≤ p.k := by exact_mod_cast he
  have h1 : ratio p * t ≤ 32 * scale p p.Δ + 256 * width p * ratio p * p.k := by
    have hr := (ratio_bounds m).1
    linarith [m.Fpos x, mul_le_mul_of_nonneg_left he'
      (show 0 ≤ width p * ratio p from mul_nonneg (by linarith) hr.le)]
  have ha : ratio p * (t - 256 * width p * p.k) ≤ 32 * scale p p.Δ := by linarith
  rw [ratio, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.k])] at ha
  apply le_of_mul_le_mul_left _ (show 0 < width p by linarith)
  linarith [mul_le_mul_of_nonneg_right (width_sq m h.le) (Nat.cast_nonneg (α := ℝ) p.k)]

end

end LongTails.Proofs.PrecisionRecovery
