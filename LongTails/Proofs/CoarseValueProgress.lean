import LongTails.Proofs.CoarseValueMove
import LongTails.Proofs.CoarseValueLedger

open LongTails.Setups.CoarseValueStationarity LongTails.Algorithms.CoarseValueSearch
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Proofs.CorruptedFirstOrderWalk (root)
open LongTails.Proofs.CorruptedFirstOrderEstimates
open LongTails.Proofs.CoarseValueBlock LongTails.Proofs.CoarseValueLedger

namespace LongTails.Proofs.CoarseValueProgress

noncomputable section

open Classical

variable (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)

def vote (x : Space p.d) (v : ℕ) : ℝ :=
  if ‖g x‖ ≤ 3 * p.ε / 4 then v else -(v : ℝ)

def Inv (t e : ℕ) : State (Space p.d) → Prop
  | .anchor vs => vs.length = t ∧ t ≤ 2 * p.k ∧ valueErrors vs (f p.x0) p.η ≤ e
  | .check a ps x vs =>
    Base p f a ps x ∧ vs.length ≤ 2 * width p ∧
    ∃ b, valueErrors vs (f x) p.η ≤ b ∧ time p (score p f a ps x) t e b vs.length
  | .walk a ps x y i v =>
    Base p f a ps x ∧ i < size p ∧ v ≤ p.k ∧ (3 * p.ε / 4 < ‖g y‖ → v ≤ e) ∧
    ∃ b c, (b ≤ width p → ready p f a ps.length x) ∧
      LongTails.Proofs.CoarseValueBlock.Path (scaled p f) (magnitude p f) x y i c ∧
      time p (score p f a ps x) t e (b + c) (2 * width p + 1 + i + vote p g y v)
  | .done y => ‖gradient f y‖ ≤ p.ε

lemma anchor_step (vs : List ℝ) (r : ℝ × Space p.d) (t e c : ℕ) (hb : e + c ≤ p.k)
    (hr : c = 0 → accurate p f g p.x0 r) (hi : Inv p f g t e (.anchor vs)) :
    Inv p f g (t + 1) (e + c) (advance p (.anchor vs) r) := by
  obtain ⟨hlen, ht, he⟩ := hi
  have hv := append_value vs (f p.x0) r.1 p.η he (fun h => (hr h).1)
  simp only [advance]
  split
  · exact ⟨by simp [hlen], by omega, hv⟩
  · have hlen' : (r.1 :: vs).length = 2 * p.k + 1 := by simp; omega
    obtain ⟨h₁, h₂⟩ := anchor_bounds _ _ _ _ hlen' (hv.trans hb)
    refine ⟨⟨h₁, h₂, rfl⟩, Nat.zero_le _, 0, by simp [valueErrors], ?_⟩
    have htr : (t : ℝ) ≤ 2 * p.k := by exact_mod_cast ht
    simp only [time, score, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero]
    have hc := (costs p).2.1
    nlinarith [mul_nonneg (show 0 ≤ charge p + 2 by linarith)
      (show (0 : ℝ) ≤ e + c by positivity)]

lemma check_step (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) (vs : List ℝ)
    (r : ℝ × Space p.d) (t e c : ℕ) (hr : c = 0 → accurate p f g x r)
    (hi : Inv p f g t e (.check a ps x vs)) :
    Inv p f g (t + 1) (e + c) (advance p (.check a ps x vs) r) := by
  obtain ⟨ha, hlen, b, hb, ht⟩ := hi
  have hv := append_value vs (f x) r.1 p.η hb (fun h => (hr h).1)
  have hn := tick p ht c
  simp only [advance]
  split
  · refine ⟨ha, by simp; omega, b + c, hv, ?_⟩
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hn
  · have hlen' : (r.1 :: vs).length = 2 * width p + 1 := by simp; omega
    have he : (vs.length : ℝ) = 2 * width p := by
      exact_mod_cast (show vs.length = 2 * width p by omega)
    rw [he] at hn
    have hval (h : b + c ≤ width p) := anchor_bounds _ _ _ _ hlen' (hv.trans h)
    split
    · rename_i hpass
      refine ⟨ha, size_pos p, Nat.zero_le _, fun _ => Nat.zero_le _, b + c, 0, ?_, .start, ?_⟩
      · intro h
        unfold pass at hpass
        unfold ready
        split <;> rename_i hh <;> simp only [hh, ite_true, ite_false] at hpass
        · linarith [(hval h).1]
        · exact hpass
      · simpa [vote] using hn
    · rename_i hnpass
      have hs : 2 * (width p : ℝ) + 1 ≤ span p := le_add_of_nonneg_right (by positivity)
      have hc := (costs p).1
      cases ps with
      | nil =>
        refine ⟨ha, Nat.zero_le _, 0, by simp [valueErrors], ?_⟩
        simp only [List.length_nil, Nat.cast_zero]
        apply finish p hn hs (sub_le_self _ hc.le)
        intro h
        exfalso
        apply hnpass
        unfold pass
        split
        · have hx : x = p.x0 := ha.2.2
          have hv' := (hval h).2
          rw [hx] at hv'
          simp only [List.length_nil, Nat.cast_zero, zero_mul]
          linarith [ha.1]
        · rfl
      | cons y ys =>
        refine ⟨⟨ha.1, ha.2.1, ha.2.2⟩, Nat.zero_le _, 0, by simp [valueErrors],
          ?_⟩
        simp only [List.length_nil, Nat.cast_zero]
        apply finish p hn hs
        · rw [score]; split <;> linarith
        · intro h
          have hn' : ¬good p f a (ys.length + 1) x := by
            rintro ⟨hh, hx⟩
            apply hnpass
            rw [pass, ite_eq_left hh, List.length_cons]
            linarith [(hval h).2]
          rw [score, ite_eq_right hn']
          linarith

end

end LongTails.Proofs.CoarseValueProgress
