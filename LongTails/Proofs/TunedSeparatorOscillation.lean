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


private noncomputable def slack (k : ℝ) := 3 * tail k (15/32)

private lemma slack_bounds {k : ℝ} (hk : 8192 ≤ k) : 0 ≤ slack k ∧ slack k ≤ 1/64 := by
  have h := tails_compare (k := k) (l := 0) (r := 15/32) (C := 192) (by linarith)
  rw [show tail k 0 = 1 by simp [tail]] at h
  unfold slack
  exact ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, by linarith⟩

private lemma drift_far {k H y : ℝ} (hk : 8192 ≤ k) (hH : |H| ≤ 1/32) (hy : 1/2 ≤ y) :
    drift k H y ≤ slack k := by
  have hk' : 0 ≤ k := by linarith
  exact (drift_bounds hk' hH (by linarith : 3/16 ≤ y)).2.trans
    (mul_le_mul_of_nonneg_left (tail_anti hk' (by linarith : 15/32 ≤ y - 1/32)) (by norm_num))

private lemma shift_interval {k H y l u : ℝ} (hk : 8192 ≤ k) (hH : |H| ≤ 1/32)
    (hl : 3/16 ≤ l) (hlo : l + 2*slack k ≤ 3/8) (hhi : 1/2 + 1/64 ≤ u)
    (hy : l ≤ y) (hy' : y ≤ u) :
    l + 2*slack k ≤ y + drift k H y ∧ y + drift k H y ≤ u + slack k := by
  obtain ⟨ha, hb⟩ := drift_small hk hH (hl.trans hy)
  constructor
  · rcases le_total y (3/8) with h | h
    · have hk' : 0 ≤ k := by linarith
      have hc := tails_compare (k := k) (l := 13/32) (r := 15/32) (C := 12) (by linarith)
      have hd := (drift_bounds hk' hH (hl.trans hy)).1
      have he := tail_anti hk' (by linarith : y + 1/32 ≤ 13/32)
      unfold slack
      linarith
    · linarith
  · rcases le_total (1/2) y with h | h
    · exact add_le_add hy' (drift_far hk hH h)
    · linarith [(slack_bounds hk).1]

private def safe (k y : ℝ) : Prop :=
  (1/4 ≤ y ∧ y ≤ 3/4) ∨
  (1/4 - slack k ≤ -y ∧ -y ≤ 3/4 - 2*slack k) ∨
  (5/4 + slack k ≤ y ∧ y ≤ 7/4 - slack k)

private lemma safe_next {k H y : ℝ} (hk : 8192 ≤ k) (hH : |H| ≤ 1/32) (hy : safe k y) :
    safe k (next k H y) := by
  obtain ⟨hs, hs'⟩ := slack_bounds hk
  rcases hy with ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩
  · obtain ⟨ha, hb⟩ := shift_interval hk hH (by norm_num) (by linarith) (by norm_num) hl hu
    right; left; rw [next_pos]; constructor <;> linarith
  · have hn : |-H| ≤ 1/32 := by rwa [abs_neg]
    obtain ⟨ha, hb⟩ := shift_interval hk hn (by linarith) (by linarith) (by linarith) hl hu
    right; right
    rw [← neg_neg y, next_neg]; constructor <;> linarith
  · have ha := (drift_small hk hH (by linarith : 3/16 ≤ y)).1
    have hb := drift_far hk hH (by linarith : 1/2 ≤ y)
    left; rw [next_pos]; constructor <;> linarith

lemma trace_at {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (T : ℕ) (hy : y 0 = 1/2)
    (hH : ∀ j < T, |H j| ≤ 1/32) (hs : ∀ j < T, y (j+1) = next k (H j) (y j)) :
    3/16 ≤ |y T| := by
  have h (j : ℕ) (hj : j ≤ T) : safe k (y j) := by
    induction j with
    | zero => left; rw [hy]; norm_num
    | succ j ih =>
      rw [hs j hj]
      exact safe_next hk (hH j hj) (ih (by omega))
  obtain ⟨ha, hb⟩ := slack_bounds hk
  rcases h T le_rfl with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ <;>
    linarith [le_abs_self (y T), neg_le_abs (y T)]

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
