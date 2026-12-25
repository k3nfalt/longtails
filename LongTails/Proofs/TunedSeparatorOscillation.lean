import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

namespace LongTails.Proofs.TunedSeparatorOscillation

noncomputable def tail (k x : ℝ) : ℝ := Real.exp (-(k * x))

lemma tail_anti {k x y : ℝ} (hk : 0 ≤ k) (h : x ≤ y) : tail k y ≤ tail k x :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hk))

lemma tails_compare {k l r C : ℝ} (h : C ≤ 1 + k * (r - l)) :
    C * tail k r ≤ tail k l := by
  calc
    _ ≤ Real.exp (k * (r - l)) * tail k r :=
      mul_le_mul_of_nonneg_right (h.trans (by linarith [Real.add_one_le_exp (k * (r - l))]))
        (Real.exp_pos _).le
    _ = _ := by unfold tail; rw [← Real.exp_add]; congr 1; ring

lemma sigmoid_tail {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    tail k x / 2 ≤ Real.sigmoid (-(k * x)) ∧ Real.sigmoid (-(k * x)) ≤ tail k x := by
  rw [tail, Real.sigmoid_def, neg_neg, Real.exp_neg]
  have he := Real.one_le_exp (mul_nonneg hk hx)
  have hp := Real.exp_pos (k * x)
  constructor <;> field_simp <;> linarith

noncomputable def drift (k H y : ℝ) : ℝ :=
  2 * Real.sigmoid (-(k * (H + 2 * y))) + Real.sigmoid (-(k * (y - H)))

noncomputable def next (k H y : ℝ) : ℝ :=
  y + 2 * Real.sigmoid (-(k * (H + 2 * y))) - Real.sigmoid (-(k * (H - y)))

lemma next_pos (k H y : ℝ) : next k H y = y - 1 + drift k H y := by
  have h := Real.sigmoid_neg (-(k * (y - H)))
  rw [show - -(k * (y - H)) = -(k * (H - y)) by ring] at h
  unfold next drift
  linarith

lemma next_neg (k H y : ℝ) : next k H (-y) = -y + 2 - drift k (-H) y := by
  unfold next drift
  rw [show -(k * (H + 2 * -y)) = - (-(k * (-H + 2 * y))) by ring,
    Real.sigmoid_neg, show H - -y = y - -H by ring]
  ring

lemma drift_bounds {k H y : ℝ} (hk : 0 ≤ k) (hH : |H| ≤ 1 / 32) (hy : 3 / 16 ≤ y) :
    tail k (y + 1 / 32) / 2 ≤ drift k H y ∧ drift k H y ≤ 3 * tail k (y - 1 / 32) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hH
  obtain ⟨_, ha⟩ := sigmoid_tail hk (show 0 ≤ H + 2 * y by linarith)
  obtain ⟨hb, hb'⟩ := sigmoid_tail hk (show 0 ≤ y - H by linarith)
  have hl := tail_anti hk (show y - H ≤ y + 1 / 32 by linarith)
  have hu := tail_anti hk (show y - 1 / 32 ≤ H + 2 * y by linarith)
  have hu' := tail_anti hk (show y - 1 / 32 ≤ y - H by linarith)
  unfold drift
  constructor
  · linarith [Real.sigmoid_nonneg (-(k * (H + 2 * y)))]
  · linarith

lemma drift_small {k H y : ℝ} (hk : 8192 ≤ k) (hH : |H| ≤ 1 / 32) (hy : 3 / 16 ≤ y) :
    0 ≤ drift k H y ∧ drift k H y ≤ 1 / 64 := by
  obtain ⟨hl, hu⟩ := drift_bounds (by linarith : 0 ≤ k) hH hy
  have htail := tails_compare (k := k) (l := 0) (r := y - 1 / 32) (C := 192)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ y - 1 / 32 by linarith)])
  simp only [tail, mul_zero, neg_zero, Real.exp_zero] at htail
  have hp : 0 < tail k (y + 1 / 32) := Real.exp_pos _
  change 192 * tail k (y - 1 / 32) ≤ 1 at htail
  constructor <;> linarith

private lemma drift_compare {k H G x y : ℝ} (hk : 8192 ≤ k) (hH : |H| ≤ 1/32)
    (hG : |G| ≤ 1/32) (hx : 3/16 ≤ x) (hx' : x ≤ 3/8) (hy : 1/2 ≤ y) :
    2 * drift k G y ≤ drift k H x := by
  have hk' : 0 ≤ k := by linarith
  have ha := (drift_bounds hk' hH hx).1
  have hb := (drift_bounds hk' hG (by linarith : 3/16 ≤ y)).2
  have hc := tails_compare (k := k) (l := x + 1/32) (r := y - 1/32) (C := 12)
    (by nlinarith [mul_le_mul_of_nonneg_left (show 1/16 ≤ (y-1/32)-(x+1/32) by linarith) hk'])
  linarith

private lemma three_steps {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (T : ℕ)
    (hy : 1/4 ≤ y 0 ∧ y 0 ≤ 3/4)
    (hH : ∀ j < T, |H j| ≤ 1/32) (hs : ∀ j < T, y (j+1) = next k (H j) (y j)) :
    3/16 ≤ |y T| := by
  induction T using Nat.strong_induction_on generalizing H y with
  | h T ih =>
    rcases T with _ | T
    · linarith [le_abs_self (y 0)]
    have h₀ := hH 0 (by omega)
    have hu := drift_small hk h₀ (by linarith : 3/16 ≤ y 0)
    have h₁ := hs 0 (by omega)
    rw [next_pos] at h₁
    rcases T with _ | T
    · linarith [neg_le_abs (y 1)]
    have hmid : |-(H 1)| ≤ 1/32 := by rw [abs_neg]; exact hH 1 (by omega)
    have hm : 3/16 ≤ -y 1 := by linarith
    have hv := drift_small hk hmid hm
    have h₂ := hs 1 (by omega)
    rw [← neg_neg (y 1), next_neg] at h₂
    rcases T with _ | T
    · linarith [le_abs_self (y 2)]
    have hlast := hH 2 (by omega)
    have hw := drift_small hk hlast (by linarith : 3/16 ≤ y 2)
    have h₃ := hs 2 (by omega)
    rw [next_pos] at h₃
    have cycle : 1/4 ≤ y 3 ∧ y 3 ≤ 3/4 := by
      constructor
      · by_cases hx : y 0 ≤ 3/8
        · linarith [drift_compare hk h₀ hmid (by linarith) hx (by linarith : 1/2 ≤ -y 1)]
        · linarith
      · by_cases hx : 5/8 ≤ y 0
        · have hm' : -y 1 ≤ 3/8 := by linarith
          linarith [drift_compare hk hmid h₀ hm hm' (by linarith : 1/2 ≤ y 0),
            drift_compare hk hmid hlast hm hm' (by linarith : 1/2 ≤ y 2)]
        · linarith
    exact ih T (by omega) (fun j => H (j+3)) (fun j => y (j+3)) cycle
      (fun j hj => hH _ (by omega)) (fun j hj => hs (j+3) (by omega))

lemma trace_at {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (T : ℕ) (hy : y 0 = 1/2)
    (hH : ∀ j < T, |H j| ≤ 1/32) (hs : ∀ j < T, y (j+1) = next k (H j) (y j)) :
    3/16 ≤ |y T| :=
  three_steps hk H y T (by rw [hy]; norm_num) hH hs

lemma common_failure {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (t : ℕ)
    (h₀ : H 0 = 0) (hy : y 0 = 0) (hH : ∀ j ≤ t, |H j| ≤ 1/32)
    (hs : ∀ j, y (j+1) = next k (H j) (y j)) :
    k*(H t + 2*y t) ≤ 0 ∨ k*(H t - y t) ≤ 0 := by
  cases t with
  | zero => simp [h₀, hy]
  | succ t =>
    have hm := trace_at hk (fun j => H (j+1)) (fun j => y (j+1)) t
      (by norm_num [hs 0, h₀, hy, next]) (fun j hj => hH _ (by omega)) (fun j _ => hs _)
    have hu := (abs_le.mp (hH (t+1) le_rfl)).2
    rcases le_total 0 (y (t+1)) with h | h
    · rw [abs_of_nonneg h] at hm
      exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · rw [abs_of_nonpos h] at hm
      exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

end LongTails.Proofs.TunedSeparatorOscillation
