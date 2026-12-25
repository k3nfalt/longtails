import LongTails.Algorithms.CoarseValueSearch
import LongTails.Proofs.CoarseValueBlock
import LongTails.Proofs.CorruptedFirstOrderProgress

open LongTails.Setups.CoarseValueStationarity LongTails.Algorithms.CoarseValueSearch
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Proofs.CorruptedFirstOrderWalk (root)
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.CoarseValueLedger

noncomputable section
open Classical

def span (p : Params) : ℝ := 2 * width p + 1 + size p

def charge (p : Params) : ℝ := 20000 * (width p : ℝ)

lemma costs (p : Params) :
    0 < span p ∧ 2 ≤ charge p ∧ 2 * span p ≤ charge p * width p ∧
      span p ≤ 2 * size p := by
  have hw : (1 : ℝ) ≤ width p := by unfold width; push_cast; simp
  unfold span charge size
  push_cast
  refine ⟨by positivity, by linarith, ?_, ?_⟩ <;> nlinarith

variable (p : Params) (f : Space p.d → ℝ) (a : ℝ)

def good (j : ℕ) (x : Space p.d) : Prop :=
  p.η ≤ p.Δ ∧ f x + p.η ≤ a - j * dropSize p

def score : List (Space p.d) → Space p.d → ℝ
  | [], _ => 0
  | y :: ys, x => score ys y + if good p f a (ys.length + 1) x then span p else -span p
termination_by ps _ => ps.length

def time (r : ℝ) (t e b : ℕ) (s : ℝ) : Prop :=
  (t : ℝ) + charge p * b ≤ 2 * p.k + 1 + (charge p + 2) * e + r + s

lemma tick {r s : ℝ} {t e b : ℕ} (h : time p r t e b s) (c : ℕ) :
    time p r (t + 1) (e + c) (b + c) (s + 1) := by
  unfold time at *
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) c]

lemma finish {r r' s : ℝ} {t e b : ℕ} (h : time p r t e b s) (hs : s ≤ span p)
    (hlo : r - span p ≤ r') (hhi : b ≤ width p → r + span p ≤ r') :
    time p r' t e 0 0 := by
  obtain ⟨_, hc, hm, _⟩ := costs p
  unfold time at *
  rw [Nat.cast_zero, mul_zero]
  by_cases hb : b ≤ width p
  · linarith [hhi hb, mul_nonneg (show 0 ≤ charge p by linarith) (Nat.cast_nonneg b)]
  · have hb' : (width p : ℝ) ≤ b := by exact_mod_cast le_of_not_ge hb
    linarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ charge p by linarith)]

def Base (ps : List (Space p.d)) (x : Space p.d) : Prop :=
  f p.x0 + p.η ≤ a ∧ a ≤ f p.x0 + 3 * p.η ∧ root ps x = p.x0

def ready (j : ℕ) (x : Space p.d) : Prop :=
  if p.η ≤ p.Δ then f x ≤ a - j * dropSize p + p.η else j = 0

lemma append_value (vs : List ℝ) (z v η : ℝ) {e b : ℕ} (he : valueErrors vs z η ≤ e)
    (h : b = 0 → |v - z| ≤ η) : valueErrors (v :: vs) z η ≤ e + b := by
  by_cases hh : η < |v - z|
  · have hn : b ≠ 0 := fun hb => (not_lt_of_ge (h hb)) hh
    simp [valueErrors, hh] at he ⊢
    omega
  · simpa [valueErrors, List.filter_cons, hh] using he.trans (Nat.le_add_right e b)

end

end LongTails.Proofs.CoarseValueLedger
