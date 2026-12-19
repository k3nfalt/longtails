import LongTails.Proofs.FeedbackTrajectory

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

namespace Trial

variable {p : Params} (a : Trial p)

structure Calibrated : Prop where
  valid : valid p
  hn : 0 < a.c.N
  hm : 0 < a.c.m
  hs : 0 < a.c.s
  raw : 256 * (a.c.N : ℝ)^3 * p.D^2 ≤ (a.c.m : ℝ)^2 * (p.L*p.R)^2
  grid : 256 * a.c.N * ((p.d : ℝ)+1) * a.c.s^2 = (p.L*p.R)^2
  pool : ∀ i xs, energy (a.r i) xs ≤ (xs.length : ℝ) * p.D^2

lemma accumulate (h : a.Calibrated) (i : Fin 2) (k : ℕ) (hk : k ≤ a.c.N) :
    let m : ℝ := a.c.m
    4 * m ^ 3 * bill (a.err i) (k+1) ≤
      80 * (a.c.N : ℝ) ^ 2 * energy (a.r i) (a.history k) +
        k * (32 * m ^ 3 * p.d * a.c.s ^ 2) := by
  dsimp only
  induction k with
  | zero =>
    change _ ≤ 80 * _ * energy (a.r i) [] + _
    simp [bill, err_zero, energy]
  | succ k ih =>
    have ht := ih (by omega)
    let y := (k : ℝ)+1
    have hy : 1 ≤ y := by unfold y; simp
    have hn : y ≤ a.c.N := by unfold y; exact_mod_cast hk
    have hw : (y+1)^2 ≤ 4*y^2 := by nlinarith
    have hd : 0 ≤ energy (a.r i) (a.history (k+1)) - energy (a.r i) (a.history k) := by
      rw [next_history, extend_energy, add_sub_cancel_left]
      positivity
    have ha := mul_le_mul_of_nonneg_left (a.error_step h.hm h.hs i k) (sq_nonneg y)
    have hb := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (a.c.m : ℝ)^3 * ‖a.err i (k+1)‖^2 by positivity)
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ y) hn 2) hd
    have hs : y^2 * (spacing a.c k)^2 = a.c.s^2 := by
      rw [← mul_pow, spacing, mul_div_cancel₀ _ (by positivity : (k : ℝ)+1 ≠ 0)]
    have he := congrArg (fun z => (a.c.m : ℝ)^3 * p.d * z) hs
    unfold bill at ht ⊢
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change 4 * _ * (_ + (y+1)^2 * _) ≤ _ + y * _
    unfold y at *
    linarith only [ht, ha, hb, hc, he]

lemma local_bill (h : a.Calibrated) (i : Fin 2) :
    4 * bill (a.err i) (a.c.N+1) ≤ (p.L*p.R)^2 := by
  have ha := a.accumulate h i a.c.N le_rfl
  dsimp only at ha
  have hb := h.pool i (a.history a.c.N)
  rw [history_length] at hb
  push_cast at hb
  have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg (a.c.N : ℝ))
  have hd := mul_le_mul_of_nonneg_left h.raw (Nat.cast_nonneg (α := ℝ) a.c.m)
  have he := congrArg (fun z => (a.c.m : ℝ)^3 * z) h.grid
  have hm := h.hm
  apply le_of_mul_le_mul_left _ (show 0 < 256 * (a.c.m : ℝ)^3 by positivity)
  linarith only [ha,hc,hd,he,show 0 ≤ (a.c.m : ℝ)^3 * a.c.N * a.c.s^2 by positivity,
    show 0 ≤ (a.c.m : ℝ)^3 * (p.L*p.R)^2 by positivity]

lemma combined (h : a.Calibrated) : bill a.E (a.c.N+1) ≤ (p.L*p.R)^2 := by
  have ht : bill a.E (a.c.N+1) ≤
      2 * bill (a.err 0) (a.c.N+1) + 2 * bill (a.err 1) (a.c.N+1) := by
    unfold bill
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold E
    linarith only [mul_le_mul_of_nonneg_left (square_add (a.err 0 i) (a.err 1 i))
      (sq_nonneg ((i : ℝ)+1))]
  linarith only [ht, a.local_bill h 0, a.local_bill h 1]

lemma err_cost (h : a.Calibrated) (i : Fin 2) :
    ∑ k ∈ Finset.range a.c.N, ((k : ℝ)+1)^2 *
      ‖a.v i (k+1) - a.g i (a.y k)‖^2 ≤ (p.L*p.R)^2 := by
  let f := fun k : ℕ => ((k : ℝ)+1)^2 * ‖a.err i k‖^2
  have hb : ∑ k ∈ Finset.range a.c.N, f k ≤ bill (a.err i) (a.c.N+1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
      fun j _ _ => by unfold f; positivity
  have he : ∑ k ∈ Finset.range a.c.N, f (k+1) ≤ bill (a.err i) (a.c.N+1) := by
    change _ ≤ ∑ k ∈ Finset.range (a.c.N+1), f k
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (by unfold f; positivity)
  refine le_trans (b := ∑ k ∈ Finset.range a.c.N, (2*f k + 2*f (k+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro k _
    rw [velocity a h.hm, add_sub_assoc, add_sub_cancel_left]
    unfold f
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left (square_sub (a.err i k) (a.err i (k+1)))
      (sq_nonneg ((k : ℝ)+1)), mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ)+1) (le_add_of_nonneg_right zero_le_one) 2)
      (sq_nonneg ‖a.err i (k+1)‖)]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hb,he,a.local_bill h i]

end Trial

end

end LongTails.Proofs.TimedFeedback
