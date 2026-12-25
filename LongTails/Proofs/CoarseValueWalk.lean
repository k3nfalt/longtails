import LongTails.Proofs.CoarseValueProgress

open LongTails.Setups.CoarseValueStationarity LongTails.Algorithms.CoarseValueSearch
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Proofs.CoarseValueBlock LongTails.Proofs.CoarseValueLedger

namespace LongTails.Proofs.CoarseValueProgress

open Classical

variable {p : Params} {f : Space p.d → ℝ} {g : Space p.d → Space p.d}

lemma good_end (hp : spec.valid p) (hgap : ∀ z, f p.x0 - f z ≤ p.Δ)
    {a : ℝ} {ps : List (Space p.d)} {x z : Space p.d}
    (ha : Base p f a ps x) (hr : ready p f a ps.length x)
    {b : ℕ} (hb : b ≤ width p)
    (h : LongTails.Proofs.CoarseValueBlock.Path (scaled p f) (magnitude p f) x z (size p) b) :
    good p f a (ps.length + 1) z := by
  have hd := large_drop hp
  obtain ⟨hL, he, hΔ, hη⟩ := hp
  have hs : 0 < stride p := by unfold stride; positivity
  have ht : 0 < dropSize p := by unfold dropSize; have := size_pos p; positivity
  have hf := block h (fun x => div_nonneg (norm_nonneg _) he.le) (64 * width p) rfl (by omega)
  unfold scaled at hf
  rw [div_le_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)] at hf
  have hdec : f z ≤ f x - 2 * dropSize p := by unfold dropSize; linarith
  unfold ready at hr
  split at hr
  · rename_i hh
    rw [min_eq_left hh] at hd
    refine ⟨hh, ?_⟩
    push_cast
    linarith
  · rename_i hh
    rw [min_eq_right (le_of_not_ge hh)] at hd
    have hnil := List.length_eq_zero_iff.mp hr
    subst ps
    have hx : x = p.x0 := ha.2.2
    rw [hx] at hdec
    exfalso
    linarith [hgap z]

lemma vote_tick {r s w w' : ℝ} {t e b c : ℕ}
    (ht : time p r t e b (s + w)) (h : w - 1 ≤ w') (hc : c = 0 → w + 1 ≤ w') :
    time p r (t + 1) (e + c) b (s + w') := by
  unfold time at *
  push_cast
  by_cases hz : c = 0
  · specialize hc hz
    rw [hz, Nat.cast_zero]
    linarith
  · have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    nlinarith [(costs p).2.1]

lemma walk_step (hp : spec.valid p) (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hgap : ∀ z, f p.x0 - f z ≤ p.Δ)
    (herr : ∀ x, ‖g x - gradient f x‖ ≤ p.ε / 8)
    (a : ℝ) (ps : List (Space p.d)) (x y : Space p.d) (i v : ℕ)
    (r : ℝ × Space p.d) (t e c : ℕ) (hlim : e + c ≤ p.k)
    (hr : c = 0 → accurate p f g y r)
    (hi : Inv p f g t e (.walk a ps x y i v)) :
    Inv p f g (t + 1) (e + c) (advance p (.walk a ps x y i v) r) := by
  obtain ⟨ha, hi, hv, hvote, b, j, hready, hpath, ht⟩ := hi
  simp only [advance]
  split
  · rename_i hsmall
    have hclean (hz : c = 0) : ‖g y‖ ≤ 3 * p.ε / 4 := (hr hz).2 ▸ hsmall
    have hbad (h : 3 * p.ε / 4 < ‖g y‖) : v + 1 ≤ e + c := by
      have hn : c ≠ 0 := fun hz => (not_lt_of_ge (hclean hz)) h
      have := hvote h
      omega
    split
    · have hgood : ‖g y‖ ≤ 3 * p.ε / 4 := le_of_not_gt fun h => by have := hbad h; omega
      change ‖gradient f y‖ ≤ p.ε
      have hn := norm_sub_norm_le (gradient f y) (g y)
      rw [norm_sub_rev] at hn
      linarith [herr y, hp.2.1]
    · refine ⟨ha, hi, by omega, hbad, b, j, hready, hpath, vote_tick ht ?_ ?_⟩
      · unfold vote; split <;> push_cast <;> linarith
      · intro hz
        simp [vote, hclean hz]
  · rename_i hbig
    split
    · rename_i hvpos
      have heq : ((v - 1 : ℕ) : ℝ) = v - 1 := by rw [Nat.cast_sub hvpos, Nat.cast_one]
      refine ⟨ha, hi, by omega, fun h => by have := hvote h; omega,
        b, j, hready, hpath, vote_tick ht ?_ ?_⟩
      · unfold vote; rw [heq]; split <;> linarith
      · intro hz
        rw [(hr hz).2] at hbig
        rw [vote, vote, ite_eq_right hbig, ite_eq_right hbig, heq]
        linarith
    · have hv0 : v = 0 := by omega
      subst v
      have hnext := move_path (c := c) hp hg hl (lt_of_not_ge hbig) hpath
        (fun hz => by rw [(hr hz).2]; exact herr y)
      have hn := tick p ht c
      rw [Nat.add_assoc, show vote p g y 0 = 0 by simp [vote], add_zero, add_assoc _ (i : ℝ) 1,
        ← Nat.cast_succ] at hn
      split
      · refine ⟨ha, by assumption, Nat.zero_le _, fun _ => Nat.zero_le _, b, j + c,
          hready, hnext, ?_⟩
        simpa [vote] using hn
      · have heq : i + 1 = size p := by omega
        rw [show i.succ = size p from heq] at hn
        rw [heq] at hnext
        refine ⟨⟨ha.1, ha.2.1, ha.2.2⟩, Nat.zero_le _, 0, by simp [CorruptedFirstOrderEstimates.valueErrors],
          ?_⟩
        simp only [List.length_nil, Nat.cast_zero]
        apply finish p hn (show 2 * (width p : ℝ) + 1 + size p ≤ span p from le_rfl)
        · rw [score]; split <;> linarith [(costs p).1]
        · intro hb
          have hh := good_end hp hgap ha (hready (by omega)) (by omega) hnext
          rw [score, ite_eq_left hh]

end LongTails.Proofs.CoarseValueProgress
