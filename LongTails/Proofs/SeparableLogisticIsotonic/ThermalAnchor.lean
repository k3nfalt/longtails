import LongTails.Proofs.SeparableLogisticIsotonic.ThermalCell

namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic

def clipped (s h : ℕ→ℝ) : ℕ→ℝ
  | 0 => max (h 0) (s 0)
  | i+1 => min (clipped s h i) (max (h (i+1)) (s (i+1)))

lemma clip_mem (s h : ℕ→ℝ) (down : Antitone h) (i : ℕ) :
    h i≤clipped s h i ∧ clipped s h i≤max (h i) (s i) := by
  induction i with
  | zero => exact ⟨le_max_left ..,le_rfl⟩
  | succ i ih =>
    exact ⟨le_min ((down (Nat.le_succ i)).trans ih.1) (le_max_left ..),min_le_right ..⟩

lemma clip_down (s h : ℕ→ℝ) : Antitone (clipped s h) := antitone_nat_of_succ_le (fun _=>min_le_left ..)

lemma clip_jump (s h : ℕ→ℝ) (j : ℕ) (jump : j=0 ∨ clipped s h j < clipped s h (j-1)) :
    s j≤clipped s h j := by
  cases j with
  | zero => exact le_max_right ..
  | succ i =>
    obtain f|f:=jump
    · omega
    · have f' : min (clipped s h i) (max (h (i+1)) (s (i+1))) < clipped s h i := by simpa [clipped] using f
      change _≤min _ _
      exact le_min ((le_max_right ..).trans (le_of_lt (lt_of_not_ge (fun e => (ne_of_lt f') (min_eq_left e))))) (le_max_right ..)

lemma clip_pay (s h : ℕ→ℝ) (down : Antitone h) (hs : ∀i,0<s i) (hh : ∀i,0<h i) (i : ℕ) :
    contact (warp (s i)/warp (h i)) ≤ contact (warp (s i)/warp (clipped s h i)) := by
  have ⟨lo,hi⟩:=clip_mem s h down i
  rcases eq_or_lt_of_le lo with e|e
  · rw [e]
  · have b : clipped s h i≤s i := le_of_not_gt (fun n => (not_lt_of_ge hi) (max_lt e n))
    have cp:=(hh _).trans e
    have wpos:=positive (hs i)
    have small:=strict (hh i) e
    have med : warp (clipped s h i)≤warp (s i):=by rcases eq_or_lt_of_le b with e|e;rw [e];exact (strict cp e).le
    have rat:=div_le_div_of_nonneg_left wpos.le (positive (hh _)) small.le
    have r1 : 1≤warp (s i)/warp (clipped s h i):=(one_le_div (positive cp)).mpr med
    unfold contact
    nlinarith only [mul_nonneg (sub_nonneg.mpr rat) (show 0≤warp (s i)/warp (h i)+warp (s i)/warp (clipped s h i)-2 by linarith only [rat,r1])]
end
end LogisticRenewal.Thermal
