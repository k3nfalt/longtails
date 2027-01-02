import LongTails.Proofs.SignedWindow

noncomputable section

open Real LongTails.Proofs.SignedMellin
open LongTails.Proofs.SignedRelay LongTails.Proofs.SignedWindow

namespace LongTails.Proofs.SignedNormalize

def move (H : ℝ) (l : List ℝ) := l.map fun u => u * (1/H)

lemma scale_variation {H : ℝ} (hh : 0 < H) (l : List ℝ) :
    variation (move H l) = variation l / H := by
  induction l with
  | nil => simp [move, variation]
  | cons u us ih =>
    change |u * (1/H)| + variation (move H us) = (|u| + variation us)/H
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / H), ih]
    ring

lemma scale_debt {H : ℝ} (hh : 0 < H) (l : List ℝ) :
    debt (move H l) = debt l / H := by
  induction l with
  | nil => simp [move, debt]
  | cons u us ih =>
    change max (-(u * (1/H))) 0 + debt (move H us) = (max (-u) 0 + debt us)/H
    rw [ih, ← neg_mul, add_div, div_eq_mul_one_div (max (-u) 0), max_mul_of_nonneg _ _ (by positivity : 0 ≤ 1/H), zero_mul]

lemma costs {t K : ℝ} (ht : 0 < t) (hk : 0 < K) (l : List ℝ)
    (hs : ∀ u ∈ l, |u| < t^2) :
    variation l / t^2 ≤ load (3/5) t l ∧
    debt l / t^2 = bill t l ∧
    cost (3/5) (move (K*t^2) l) = load (3/5) t l / (K^(3/5:ℝ)) := by
  induction l with
  | nil => simp [variation, load, bill, debt, cost, move]
  | cons u us ih =>
    rw [List.forall_mem_cons] at hs
    obtain ⟨hv,hn,hc⟩ := ih hs.2
    have hu := small_cost (by norm_num : (0:ℝ) ≤ 3/5) hs.1
    have h1 := (div_le_one (sq_pos_of_pos ht)).mpr hs.1.le
    have h2 : max (-u) 0 / t^2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos ht)).mpr ((max_le (neg_le_abs u) (abs_nonneg _)).trans hs.1.le)
    have h3 : fee t u = max (-u) 0 / t^2 := min_eq_left h2
    rw [show variation (u::us) = |u| + variation us from rfl,
      show load (3/5) t (u::us) = unitCost (3/5) t u + load (3/5) t us from rfl,
      show debt (u::us) = max (-u) 0 + debt us from rfl,
      show bill t (u::us) = fee t u + bill t us from rfl,
      show cost (3/5) (move (K*t^2) (u::us)) =
        |u * (1/(K*t^2))|^(3/5:ℝ) + cost (3/5) (move (K*t^2) us) from rfl,
      hu, h3, hc, add_div, add_div, hn, add_div]
    refine ⟨add_le_add ?_ hv, rfl, ?_⟩
    · nth_rw 1 [← Real.rpow_one (|u| / t^2)]
      exact rpow_le_rpow_of_exponent_ge' (by positivity) h1 (by norm_num) (by norm_num)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 1/(K*t^2)),
        show |u| * (1/(K*t^2)) = (|u| / t^2) / K by ring, Real.div_rpow (by positivity) hk.le]

lemma invoice {t ζ : ℝ} (ht : 0 < t) (hz : 0 < ζ)
    {b : Block} (hb : fits t b) :
    variation b.gap / t^2 ≤ price t ζ b ∧
    load (3/5) t b.gap ≤ price t ζ b ∧
    debt b.gap / t^2 + fee t b.jump ≤ ζ * price t ζ b / 60 := by
  obtain ⟨hv,hn,_⟩ := costs ht zero_lt_one b.gap hb.1
  have he : price t ζ b = load (3/5) t b.gap + unitCost (3/5) t b.jump +
      60 * (bill t b.gap + fee t b.jump) / ζ := by simp [price, trace, load, bill]
  rw [he, hn]
  have h1 := (cost_bounds (3/5) t b.jump).1
  have h2 := (load_bounds (3/5) t b.gap).1
  have h3 := add_nonneg (bill_nonneg t b.gap) (fee_range t b.jump).1
  have h4 := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 60) h3) hz.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [mul_add ζ, mul_div_cancel₀ _ hz.ne']
  linarith [mul_nonneg hz.le (add_nonneg h2 h1)]

lemma positive_jump {t ζ : ℝ} (ht : 0 < t) (hz : 0 < ζ) {b : Block}
    (hb : fits t b) (h : ζ * price t ζ b ≤ 1) : t^2 ≤ b.jump := by
  rcases le_total 0 b.jump with h0|h0
  · simpa [abs_of_nonneg h0] using hb.2
  have he : fee t b.jump = 1 := by
    refine min_eq_right ((one_le_div (sq_pos_of_pos ht)).mpr ?_)
    exact hb.2.trans ((abs_of_nonpos h0).le.trans (le_max_left _ _))
  have hi := (invoice ht hz hb).2.2
  linarith [div_nonneg (debt_nonneg b.gap) (sq_nonneg t)]

end LongTails.Proofs.SignedNormalize
