import LongTails.Proofs.PrecisionSteps

open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

variable {p : Params} (m : Model p)

include m

lemma Model.width_ge : 1 ≤ width p := by
  unfold width
  exact le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) m.he.le)

lemma Model.size : 1 ≤ (batch p : ℝ) := m.width_ge.trans (Nat.le_ceil _)

lemma Model.sizeNat : 1 ≤ batch p := by exact_mod_cast m.size

lemma Model.resolution (h : p.η ≤ p.Δ) : scale p p.η ≤ (batch p : ℝ) ^ 2 := by
  have he := m.he
  have hb : width p ≤ (batch p : ℝ) := Nat.le_ceil _
  rw [width, min_eq_left h] at hb
  have ha := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) he.le)
    (show Real.sqrt (p.L * p.η) / p.ε ≤ batch p by linarith) 2
  rwa [div_pow, Real.sq_sqrt (mul_nonneg m.hL.le m.hv)] at ha

def Model.H (x : Space p.d) := max 0 (m.G x - batch p)

structure Travel (x y : Space p.d) (j r : ℕ) : Prop where
  near : |m.G y - m.G x| ≤ j
  cost : m.F y ≤ m.F x - j * (1 + m.H x) / 32 + r * (2 * batch p + 2 * m.H x)

lemma travel_start (x : Space p.d) (r : ℕ) : Travel m x x 0 r := by
  have h : 0 ≤ m.H x := le_max_left _ _
  constructor
  · simp
  · simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact le_add_of_nonneg_right (by positivity)

lemma travel_move (x y u : Space p.d) (j r b : ℕ) (hj : j < batch p)
    (hu : 3 * p.ε / 4 < ‖u‖) (hc : b = 0 → u = m.g y)
    (ht : Travel m x y j r) : Travel m x (move p 1 y u) (j + 1) (r + b) := by
  obtain ⟨hn, hd, hg⟩ := m.step y u hu 1 (by norm_num) le_rfl
  have hj' : (j : ℝ) ≤ batch p := by exact_mod_cast hj.le
  obtain ⟨ha, ha'⟩ := abs_le.mp ht.near
  have hlo : m.H x ≤ m.G y := max_le (m.Gpos _) (by linarith)
  have hhi : m.G y ≤ m.H x + 2 * batch p := by
    linarith [show m.G x - batch p ≤ m.H x from le_max_right _ _]
  constructor
  · push_cast
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2]
  · push_cast
    by_cases hb : b = 0
    · rw [hb, Nat.cast_zero]
      linarith [ht.cost, hg (hc hb)]
    · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have hh : 0 ≤ m.H x := le_max_left _ _
      nlinarith [ht.cost, m.size, mul_le_mul_of_nonneg_right hb'
        (show 0 ≤ 2 * (batch p : ℝ) + 2 * m.H x by positivity)]

lemma travel_drop (x y : Space p.d) (r : ℕ) (ht : Travel m x y (batch p) r)
    (hr : 64 * r ≤ batch p) :
    m.F y ≤ m.F x - batch p / 32 + 2 * (batch p : ℝ) * r := by
  have hr' : 64 * (r : ℝ) ≤ batch p := by exact_mod_cast hr
  have hh : 0 ≤ m.H x := le_max_left _ _
  nlinarith [ht.cost, mul_le_mul_of_nonneg_right hr' hh]

end

end LongTails.Proofs.PrecisionRecovery
