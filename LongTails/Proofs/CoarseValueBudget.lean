import LongTails.Proofs.CoarseValueLedger
import LongTails.Proofs.CoarseValueMove

open LongTails.Setups.CoarseValueStationarity LongTails.Algorithms.CoarseValueSearch
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Proofs.CoarseValueBlock LongTails.Proofs.CoarseValueLedger

namespace LongTails.Proofs.CoarseValueBudget

open Classical

variable {p : Params}

lemma score_length (f : Space p.d → ℝ) (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) :
    score p f a ps x ≤ ps.length * span p := by
  induction ps generalizing x with
  | nil => simp [score]
  | cons y ys ih =>
    rw [score, List.length_cons]
    push_cast
    split <;> linarith [ih y, (costs p).1]

lemma score_bound (hp : spec.valid p) (f : Space p.d → ℝ) (a : ℝ)
    (ha : a ≤ f p.x0 + 3 * p.η) (hgap : ∀ z, f p.x0 - f z ≤ p.Δ)
    (ps : List (Space p.d)) (x : Space p.d) :
    score p f a ps x ≤ 1536 * (p.L * p.Δ / p.ε ^ 2) := by
  obtain ⟨hL, he, hd, _⟩ := hp
  induction ps generalizing x with
  | nil => rw [score]; positivity
  | cons y ys ih =>
    by_cases h : good p f a (ys.length + 1) x
    · apply (score_length f a (y :: ys) x).trans
      rw [List.length_cons]
      obtain ⟨hη, hx⟩ := h
      have hh : ((ys.length + 1 : ℕ) : ℝ) * dropSize p ≤ 3 * p.Δ := by
        linarith [hgap x]
      apply (mul_le_mul_of_nonneg_left (costs p).2.2.2 (Nat.cast_nonneg _)).trans
      unfold dropSize stride at hh
      field_simp at hh ⊢
      nlinarith
    · rw [score, ite_eq_right h]
      linarith [ih y, (costs p).1]

lemma overhead (hp : spec.valid p) :
    2 * (p.k : ℝ) + 1 + (charge p + 2) * p.k + 1536 * (p.L * p.Δ / p.ε ^ 2) +
      (span p + p.k) <
      100000 * (1 + p.L * p.Δ / p.ε ^ 2 +
        p.k * (1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε)) := by
  obtain ⟨hL, he, hd, hη⟩ := hp
  let s := Real.sqrt (p.L * min p.η p.Δ) / p.ε
  let T := p.L * p.Δ / p.ε ^ 2
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : s ^ 2 ≤ T := by
    unfold s T
    rw [div_pow, Real.sq_sqrt (by positivity)]
    gcongr
    exact min_le_right _ _
  have hw : (width p : ℝ) ≤ s + 2 := by
    unfold width
    push_cast
    linarith [Nat.ceil_lt_add_one hs]
  have hm : (width p : ℝ) ^ 2 ≤ 2 * T + 8 := by
    nlinarith [sq_nonneg (s - 2), pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2]
  have hb : span p ≤ 8192 * (width p : ℝ) ^ 2 := by
    apply (costs p).2.2.2.trans
    unfold size
    push_cast
    exact le_of_eq (by ring)
  unfold charge
  change 2 * (p.k : ℝ) + 1 + _ + 1536 * T + _ < 100000 * (1 + T + p.k * (1 + s))
  nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg p.k),
    mul_nonneg (Nat.cast_nonneg p.k) hs]

end LongTails.Proofs.CoarseValueBudget
