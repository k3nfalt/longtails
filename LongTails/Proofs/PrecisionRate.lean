import LongTails.Proofs.PrecisionClock

open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

variable {p : Params} (m : Model p)

def limit (p : Params) := 2 ^ 21 * (1 + scale p p.Δ + p.k * width p)

include m

lemma costs (t : ℕ) (ht : (t : ℝ) ≤
    2 * p.k + 1 + 128 * scale p p.Δ + 524296 * (batch p : ℝ) * p.k + 4 * batch p) :
    (t : ℝ) + 3 * p.k < limit p := by
  have hd : 0 ≤ scale p p.Δ := m.Fpos p.x0 |>.trans m.bound
  have hw := m.width_ge
  have hb : (batch p : ℝ) ≤ width p + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h1 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) p.k)
  have h2 := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) p.k)
  unfold limit
  linarith [width_bound m, Nat.cast_nonneg (α := ℝ) p.k]

lemma clock_time {ps : List (Frame (Space p.d))} {y : Frame (Space p.d)}
    {t a w i : ℕ} (ha : a ≤ p.k) (hw : w ≤ p.k) (hi : i ≤ 3 * batch p + 1)
    (hs : Stack m ps y a) (ht : Clock p t ps.length w i) :
    (t : ℝ) + 3 * p.k < limit p := by
  have hcap := (stack_safe m hs).cost
  unfold Model.cap at hcap
  have ha' : (a : ℝ) ≤ p.k := by exact_mod_cast ha
  have hw' : (w : ℝ) ≤ p.k := by exact_mod_cast hw
  have hc : (t : ℝ) ≤ 2 * p.k + 1 + (3 * (batch p : ℝ) + 1) * (ps.length + 2 * (w : ℝ)) +
      (3 * batch p + 1) := by
    unfold Clock at ht
    exact_mod_cast ht.trans (Nat.add_le_add_left hi _)
  have hn := mul_le_mul_of_nonneg_right (show 3 * (batch p : ℝ) + 1 ≤ 4 * batch p by
    linarith [m.size]) (show 0 ≤ (ps.length : ℝ) + 2 * w by positivity)
  apply costs m
  linarith [m.bound, m.size, mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℝ) (batch p)),
    mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) (batch p))]

lemma inv_time (t e : ℕ) (s : Core (Space p.d)) (he : e ≤ p.k) (hi : Inv m t e s) :
    (t : ℝ) + 3 * p.k < limit p := by
  have hd : 0 ≤ scale p p.Δ := (m.Fpos p.x0).trans m.bound
  cases s with
  | free x =>
    have hh := free_time m t e x he hi
    have hw := mul_le_mul_of_nonneg_right m.width_ge (Nat.cast_nonneg (α := ℝ) p.k)
    unfold limit
    linarith [Nat.cast_nonneg (α := ℝ) p.k]
  | start vs =>
    obtain ⟨_, _, ht, _⟩ := hi
    have ht' : (t : ℝ) < 2 * p.k + 1 := by exact_mod_cast ht
    apply costs m
    linarith [Nat.cast_nonneg (α := ℝ) (batch p),
      show (0 : ℝ) ≤ batch p * (p.k : ℝ) by positivity]
  | probe ps y vs =>
    obtain ⟨_, hl, a, r, w, h, hs, _, ht⟩ := hi
    exact clock_time m (by omega : a ≤ p.k) (by omega : w ≤ p.k)
      (by omega : vs.length ≤ 3 * batch p + 1) hs ht
  | walk ps y z x j =>
    obtain ⟨_, hj, a, r, w, h, hs, _, _, ht⟩ := hi
    exact clock_time m (by omega : a ≤ p.k) (by omega : w ≤ p.k)
      (by omega : 2 * batch p + 1 + j ≤ 3 * batch p + 1) hs ht

end

end LongTails.Proofs.PrecisionRecovery
