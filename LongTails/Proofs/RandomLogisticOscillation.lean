import LongTails.Proofs.SeparableLogisticOscillation

open Real
open LongTails.Proofs.SeparableLogisticOscillation

namespace LongTails.Proofs.RandomLogistic

noncomputable section

def swing (K H y : ℝ) : ℝ :=
  y + sigmoid (-(K*(H+y))) - sigmoid (-(K*(H-y)))

def band (K : ℝ) (j : ℕ) (y : ℝ) : Prop :=
  (j:ℝ) + 1/128 ≤ |y| ∧
  |y| ≤ j + 1 - 1/128 - tail K (1/4) - (1 - exp (-(j:ℝ)))/256

lemma very_small {K : ℝ} (hk : 2^24 ≤ K) {a : ℝ} (ha : 1/256 ≤ a) :
    tail K a ≤ 1/32768 := by
  have h := tails_compare (k:=K) (r:=a) (l:=0) (C:=32768) (by
    nlinarith [mul_le_mul hk ha (by norm_num) (by linarith)])
  simp only [tail, mul_zero, neg_zero, exp_zero] at h
  unfold tail
  linarith

lemma band_start {K y : ℝ} (hk : 2^24 ≤ K) {j : ℕ}
    (lo : j + 1/64 ≤ |y|) (hi : |y| ≤ j+1-1/64) : band K j y := by
  exact ⟨by linarith, by linarith [very_small hk (a:=1/4) (by norm_num), exp_pos (-(j:ℝ))]⟩

lemma swing_error {K H y e : ℝ} (hk : 2^24 ≤ K) (hh : |H| ≤ 1/1024)
    (hy : 1/128 ≤ |y|) (he : |e| ≤ tail K (|y|+1)) :
    ∃ d, |swing K H y + e| = abs (|y|-1+d) ∧
      tail K (|y|+1/1024)/4 ≤ d ∧ d ≤ 3*tail K (|y|-1/1024) := by
  have pos (x : ℝ) (hx : 1/128 ≤ x) (f : ℝ) (hf : |f| ≤ tail K (x+1)) :
      ∃ d, swing K H x + f = x-1+d ∧
        tail K (x+1/1024)/4 ≤ d ∧ d ≤ 3*tail K (x-1/1024) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    have kp : 0 ≤ K := by linarith
    have a := sigmoid_tail kp (show 0 ≤ H+x by linarith)
    have b := sigmoid_tail kp (show 0 ≤ x-H by linarith)
    have s := tails_compare (k:=K) (C:=4) (r:=x+1) (l:=x+1/1024) (by linarith)
    have b1 := tail_anti kp (show x-1/1024 ≤ x-H by linarith)
    have a1 := tail_anti kp (show x-1/1024 ≤ H+x by linarith)
    have a2 := tail_anti kp (show H+x ≤ x+1/1024 by linarith)
    have hf' := abs_le.mp hf
    refine ⟨sigmoid (-(K*(H+x))) + sigmoid (-(K*(x-H))) + f, ?_, ?_, ?_⟩
    · unfold swing
      rw [show -(K*(H-x)) = -(-(K*(x-H))) by ring, sigmoid_neg (-(K*(x-H)))]
      ring
    · linarith [a.1, sigmoid_nonneg (-(K*(x-H)))]
    · linarith [a.2,b.2,tail_anti kp (show x-1/1024 ≤ x+1 by linarith)]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hy he ⊢
    obtain ⟨d, hd, h'⟩ := pos y hy e he
    exact ⟨d, congrArg abs hd, h'⟩
  · rw [abs_of_nonpos h] at hy he ⊢
    obtain ⟨d, hd, h'⟩ := pos (-y) hy (-e) (by rwa [abs_neg])
    have : swing K H y + e = -(swing K H (-y) + -e) := by
      unfold swing
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
      ring
    exact ⟨d, by rw [this, hd, abs_neg], h'⟩

lemma band_next {K H y e : ℝ} {j : ℕ} (hk : 2^24 ≤ K) (hh : |H| ≤ 1/1024)
    (hy : band K j y) (he : |e| ≤ tail K (|y|+1)) :
    band K (j-1) (swing K H y + e) := by
  obtain ⟨lo,hi⟩ := hy
  obtain ⟨d, hd, dl, du⟩ := swing_error hk hh
    (by linarith [Nat.cast_nonneg (α:=ℝ) j]) he
  have dp : 0 ≤ d := le_trans (by unfold tail; positivity) dl
  have ds : d ≤ 3/32768 := by
    linarith [very_small hk (show 1/256 ≤ |y|-1/1024 by linarith [Nat.cast_nonneg (α:=ℝ) j])]
  have tp : 0 < tail K (1/4) := exp_pos _
  have ts := very_small hk (a:=1/4) (by norm_num)
  unfold band
  rw [hd]
  cases j with
  | zero =>
    norm_num at lo hi ⊢
    have h1 : |y|-1+d ≤ -(1/128) := by
      by_cases h : |y| ≤ 1/2
      · linarith
      have h' := tails_compare (k:=K) (C:=3) (l:=1/4) (r:=|y|-1/1024)
        (by nlinarith [mul_le_mul hk (le_of_not_ge h) (by norm_num) (by linarith)])
      linarith
    rw [abs_of_nonpos (by linarith : |y|-1+d ≤ 0)]
    refine ⟨by linarith, ?_⟩
    by_cases h : |y| ≤ 1/8
    · have h' := tails_compare (k:=K) (C:=4) (l:=|y|+1/1024) (r:=1/4)
        (by nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ K)])
      linarith
    · linarith
  | succ j =>
    rw [Nat.succ_sub_one, abs_of_nonneg (by push_cast at lo; linarith [Nat.cast_nonneg (α:=ℝ) j] :
      0 ≤ |y|-1+d)]
    push_cast at lo hi
    have h0 : 0 ≤ (j:ℝ) := by positivity
    have h1 : 0 ≤ K := by linarith
    have h' := tails_compare (k:=K) (C:=768) (l:=(j:ℝ)+1) (r:=|y|-1/1024)
      (by nlinarith [mul_le_mul_of_nonneg_left lo h1])
    have hl : tail K ((j:ℝ)+1) ≤ exp (-((j:ℝ)+1)) :=
      exp_le_exp.mpr (by nlinarith)
    have hj : 2*exp (-((j:ℝ)+1)) ≤ exp (-(j:ℝ)) := by
      have eh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1)
        (exp_pos (-((j:ℝ)+1))).le
      rw [← exp_add, show 1 + -((j:ℝ)+1) = -j by ring] at eh
      linarith
    constructor <;> linarith

end

end LongTails.Proofs.RandomLogistic
