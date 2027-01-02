import LongTails.Proofs.SignedScale
import LeanCertificates.Lower.Runs

noncomputable section

open LongTails.Proofs.SignedMellin
open LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedWindow

structure Block where
  gap : List ℝ
  jump : ℝ

def trace (b : Block) : List ℝ := b.gap ++ [b.jump]

def fits (t : ℝ) (b : Block) : Prop :=
  (∀ u ∈ b.gap, |u| < t^2) ∧ t^2 ≤ |b.jump|

def price (t ζ : ℝ) (b : Block) : ℝ :=
  load (3/5) t (trace b) + 60 * bill t (trace b) / ζ

def total (t ζ : ℝ) (bs : List Block) : ℝ := (bs.map (price t ζ)).sum

lemma price_nn {t ζ : ℝ} (hz : 0 < ζ) (b : Block) : 0 ≤ price t ζ b :=
  add_nonneg (load_bounds _ _ _).1 (div_nonneg
    (mul_nonneg (by norm_num) (bill_nonneg _ _)) hz.le)

lemma decompose (t : ℝ) (h : List ℝ) :
    ∃ (bs : List Block) (r : List ℝ), h = bs.flatMap trace ++ r ∧
      (∀ b ∈ bs, fits t b) ∧ (∀ u ∈ r, |u| < t^2) ∧ (bs.length : ℝ) = count t h := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨[], [], by simp [count]⟩
  | append_singleton us u ih =>
    obtain ⟨bs, r, hr, hb, hs, he⟩ := ih
    rcases le_or_gt (t^2) |u| with hm|hm
    · refine ⟨bs ++ [⟨r,u⟩], [], ?_, ?_, by simp, ?_⟩
      · simp [hr, trace]
      · simp only [List.mem_append, List.mem_singleton]
        rintro b (h|rfl)
        · exact hb b h
        · exact ⟨hs,hm⟩
      · simp [count, mark, hm] at he ⊢
        exact he
    · refine ⟨bs, r ++ [u], by simp [hr], ?_, ?_, ?_⟩
      · exact hb
      · simp only [List.mem_append, List.mem_singleton]
        rintro v (h|rfl)
        · exact hs v h
        · exact hm
      · simpa [count, mark, hm.not_ge] using he

lemma accounting {ζ : ℝ} (hz : 0 < ζ) (t : ℝ) (bs : List Block) (r : List ℝ) :
    total t ζ bs ≤ load (3/5) t (bs.flatMap trace ++ r) +
      60 * bill t (bs.flatMap trace ++ r) / ζ := by
  induction bs with
  | nil =>
    simp only [total, List.map_nil, List.sum_nil, List.flatMap_nil, List.nil_append]
    exact add_nonneg (load_bounds _ _ _).1 (div_nonneg
      (mul_nonneg (by norm_num) (bill_nonneg _ _)) hz.le)
  | cons b bs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.flatMap_cons, List.append_assoc,
      load, bill, List.map_append, List.sum_append, price, div_eq_mul_inv] at *
    linarith

lemma take_reverse {m : ℕ} (hm : 0 < m) {t ζ : ℝ} (hz : 0 < ζ) (bs : List Block)
    (hn : m+1 ≤ bs.length) (hc : total t ζ bs ≤ 60 * bs.length) :
    ∃ (pre : List Block) (b : Block) (mid suf : List Block),
      bs = pre ++ b :: (mid ++ suf) ∧ mid.length = m ∧ total t ζ mid ≤ 241 * m := by
  have hlen : (bs.reverse.map (price t ζ)).length = bs.length := by simp
  have hnn : ∀ x ∈ bs.reverse.map (price t ζ), 0 ≤ x := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact price_nn hz b
  have hs : (bs.reverse.map (price t ζ)).sum ≤ 60 * bs.length := by
    simpa [List.map_reverse, total] using hc
  obtain ⟨i, hi, hsum⟩ := Lower.exists_window hm hn (by norm_num) _ hlen hnn hs
  let x := bs.reverse.drop i
  have hx : m < x.length := by simp only [x, List.length_drop, List.length_reverse]; omega
  have hne : x.drop m ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  obtain ⟨b,r,hbr⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨r.reverse, b, (x.take m).reverse, (bs.reverse.take i).reverse, ?_, ?_, ?_⟩
  · have hh : bs.reverse = bs.reverse.take i ++ (x.take m ++ (b :: r)) := by
      rw [← hbr, List.take_append_drop, List.take_append_drop]
    have := congrArg List.reverse hh
    simpa [List.append_assoc] using this
  · simp [hx.le]
  · rw [← List.map_drop, ← List.map_take] at hsum
    norm_num at hsum
    simpa [total, List.map_reverse, x] using hsum

lemma choose_window {t ζ : ℝ} (hz : 0 < ζ) {m : ℕ} (hm : 0 < m) (h : List ℝ)
    (hr : rich (3/5) (1/20) ζ m t h) :
    ∃ (pre : List ℝ) (a : ℝ) (bs : List Block) (suf : List ℝ),
      h = pre ++ a :: (bs.flatMap trace ++ suf) ∧ t^2 ≤ |a| ∧
      (∀ b ∈ bs, fits t b) ∧ bs.length = m ∧ total t ζ bs ≤ 241 * m := by
  obtain ⟨all, r, he, hf, _, hn⟩ := decompose t h
  have hd := accounting hz t all r
  rw [← he] at hd
  unfold rich at hr
  have hl : m+1 ≤ all.length := by
    have hi : (m:ℝ) < all.length := by
      linarith [(load_bounds (3/5) t h).1, div_nonneg (bill_nonneg t h) hz.le]
    exact_mod_cast hi
  simp only [div_eq_mul_inv] at hd hr
  have hc : total t ζ all ≤ 60 * all.length := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨pre, a, mid, suf, hbs, hlen, hsum⟩ := take_reverse hm hz all hl hc
  subst all
  have ha := hf a (by simp)
  refine ⟨pre.flatMap trace ++ a.gap, a.jump, mid, suf.flatMap trace ++ r,
    ?_, ha.2, fun b hb => hf b (by simp [hb]), hlen, hsum⟩
  simp [he, trace, List.append_assoc]

end LongTails.Proofs.SignedWindow
