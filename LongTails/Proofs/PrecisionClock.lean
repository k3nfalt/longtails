import LongTails.Proofs.PrecisionStack
import LongTails.Proofs.PrecisionFree

open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

variable {p : Params} (m : Model p)

def Clock (p : Params) (t n w i : ℕ) :=
  t ≤ 2 * p.k + 1 + (3 * batch p + 1) * (n + 2 * w) + i

lemma tick {t n w i : ℕ} (h : Clock p t n w i) : Clock p (t + 1) n w (i + 1) := by
  unfold Clock at *
  omega

lemma next_clock {t n w : ℕ} (h : Clock p t n w (3 * batch p + 1)) :
    Clock p t (n + 1) w 0 := by
  unfold Clock at *
  rw [show n + 1 + 2 * w = n + 2 * w + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

lemma back {t n w n' w' : ℕ} (h : Clock p t n w (2 * batch p + 1))
    (hn : n ≤ n' + 1) (hw : w < w') : Clock p t n' w' 0 := by
  unfold Clock at *
  have hmul := Nat.mul_le_mul_left (3 * batch p + 1)
    (show n + 2 * w + 1 ≤ n' + 2 * w' by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

def Inv (t e : ℕ) : Core (Space p.d) → Prop
  | .free x => Free m t e x
  | .start vs => p.η ≤ p.Δ ∧ vs.length = t ∧ t < 2 * p.k + 1 ∧
      valueErrors vs (m.f p.x0) p.η ≤ e
  | .probe ps y vs => p.η ≤ p.Δ ∧ vs.length < 2 * batch p + 1 ∧
      ∃ a r w, e = a + r + w ∧ Stack m ps y a ∧ valueErrors vs (m.f y.x) p.η ≤ r ∧
        Clock p t ps.length w vs.length
  | .walk ps y z x j => p.η ≤ p.Δ ∧ j < batch p ∧
      ∃ a r w, e = a + r + w ∧ Stack m ps y a ∧ Forecast m y z r ∧
        Travel m y.x x j r ∧ Clock p t ps.length w (2 * batch p + 1 + j)

lemma init_inv : Inv m 0 0 (initial p) := by
  unfold initial
  split
  · rename_i h
    exact ⟨h, rfl, by omega, by simp [valueErrors]⟩
  · rename_i h
    exact ⟨lt_of_not_ge h, by simpa using m.bound⟩

lemma more_values (vs : List ℝ) (x : Space p.d) (v : ℝ × Space p.d) (r b : ℕ)
    (he : valueErrors vs (m.f x) p.η ≤ r) (hc : b = 0 → accurate p m.f m.g x v) :
    valueErrors (v.1 :: vs) (m.f x) p.η ≤ r + b := by
  by_cases h : p.η < |v.1 - m.f x|
  · have hb : b ≠ 0 := fun hb => (not_lt_of_ge (hc hb).1) h
    simp [valueErrors, h] at he ⊢
    omega
  · simpa [valueErrors, List.filter_cons, h] using he.trans (Nat.le_add_right r b)

lemma start_step (t e b : ℕ) (vs : List ℝ) (v : ℝ × Space p.d)
    (hi : Inv m t e (.start vs)) (hb : e + b ≤ p.k)
    (hc : b = 0 → accurate p m.f m.g p.x0 v) :
    Inv m (t + 1) (e + b) (advance p (.start vs) v) := by
  obtain ⟨h, hl, ht, he⟩ := hi
  have hv := more_values m vs _ v _ b he hc
  simp only [advance]
  split
  · rename_i hs
    exact ⟨h, by simp [hl], by simpa [hl] using hs, hv⟩
  · rename_i hs
    have hl' : (v.1 :: vs).length = 2 * p.k + 1 := by simp only [List.length_cons] at *; omega
    refine ⟨h, by simp, 0, 0, e + b, by omega,
      stack_root m (checked m h _ _ _ hl' (hv.trans hb)), by simp [valueErrors], ?_⟩
    unfold Clock
    omega

lemma probe_step (t e b : ℕ) (ps : List (Frame (Space p.d))) (y : Frame (Space p.d))
    (vs : List ℝ) (v : ℝ × Space p.d) (hi : Inv m t e (.probe ps y vs))
    (hc : b = 0 → accurate p m.f m.g y.x v) :
    Inv m (t + 1) (e + b) (advance p (.probe ps y vs) v) := by
  obtain ⟨h, hl, a, r, w, he, hs, hv, ht⟩ := hi
  have hv' := more_values m vs _ v _ b hv hc
  have ht' := tick ht
  simp only [advance]
  split
  · rename_i hh
    exact ⟨h, hh, a, r + b, w, by omega, hs, hv', ht'⟩
  · rename_i hh
    have hl' : (v.1 :: vs).length = 2 * batch p + 1 := by simp only [List.length_cons] at *; omega
    have ht'' : Clock p (t + 1) ps.length w (2 * batch p + 1) := by rw [← hl']; exact ht'
    have hz := fun hr : r + b ≤ batch p => checked m h _ _ _ hl' (hv'.trans hr)
    split
    · rename_i hbad
      cases ps with
      | nil =>
        rw [Stack] at hs
        have hh' : 0 < r + b := by
          by_contra! h0
          exact rejected m hbad (hz (by omega)) hs.2
        exact ⟨h, by simp, a, 0, w + (r + b), by omega, hs, by simp [valueErrors],
          back ht'' (by simp) (by omega)⟩
      | cons z tail =>
        rw [Stack] at hs
        obtain ⟨_, a', hs', ha, hp⟩ := hs
        have hh' : a' < a + r + b := by
          by_contra! h0
          exact rejected m hbad (hz (by omega)) (hp (by omega))
        exact ⟨h, by simp, a', 0, e + b - a', by omega, hs', by simp [valueErrors],
          back ht'' (by simp) (by omega)⟩
    · rename_i hpass
      exact ⟨h, m.sizeNat, a, r + b, w, by omega, hs, forecast m y _ _ (le_of_not_gt hpass) hz,
        travel_start m _ _, ht''⟩

lemma walk_step (t e b : ℕ) (ps : List (Frame (Space p.d))) (y : Frame (Space p.d))
    (z : ℝ) (x : Space p.d) (j : ℕ) (v : ℝ × Space p.d)
    (hi : Inv m t e (.walk ps y z x j)) (hu : 3 * p.ε / 4 < ‖v.2‖)
    (hc : b = 0 → accurate p m.f m.g x v) :
    Inv m (t + 1) (e + b) (advance p (.walk ps y z x j) v) := by
  obtain ⟨h, hj, a, r, w, he, hs, hf, hm, ht⟩ := hi
  have hm' := travel_move m _ _ _ j r b hj hu (fun hb => (hc hb).2) hm
  have hf' := forecast_mono m hf b
  have ht' := tick ht
  simp only [advance]
  split
  · rename_i hh
    exact ⟨h, hh, a, r + b, w, by omega, hs, hf', hm', ht'⟩
  · rename_i hh
    rw [show j + 1 = batch p by omega] at hm'
    rw [show 2 * batch p + 1 + j + 1 = 3 * batch p + 1 by omega] at ht'
    exact ⟨h, by simp, a + (r + b), 0, w, by omega, push m hs hf' hm',
      by simp [valueErrors], next_clock ht'⟩

lemma inv_step (t e b : ℕ) (s : Core (Space p.d)) (v : ℝ × Space p.d)
    (hi : Inv m t e s) (hb : e + b ≤ p.k) (hu : 3 * p.ε / 4 < ‖v.2‖)
    (hc : b = 0 → accurate p m.f m.g (point p s) v) :
    Inv m (t + 1) (e + b) (advance p s v) := by
  cases s with
  | free x => exact free_step m t e b x _ (by omega) hu (fun h => (hc h).2) hi
  | start vs => exact start_step m t e b vs v hi hb hc
  | probe ps y vs => exact probe_step m t e b ps y vs v hi hc
  | walk ps y z x j => exact walk_step m t e b ps y z x j v hi hu hc

end

end LongTails.Proofs.PrecisionRecovery
