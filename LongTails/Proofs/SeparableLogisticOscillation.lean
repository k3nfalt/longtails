import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticOscillation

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


private lemma drift_separated {k H J x y : ℝ} (hk : 8192 ≤ k)
    (hH : |H| ≤ 1/32) (hJ : |J| ≤ 1/32) (hx : 3/16 ≤ x) (hxy : x+1/8 ≤ y) :
    2*drift k J y ≤ drift k H x := by
  have hk' : 0 ≤ k := by linarith
  have gap : (1:ℝ)/16 ≤ (y-1/32)-(x+1/32) := by linarith
  have h := tails_compare (k := k) (l := x+1/32) (r := y-1/32) (C := 12)
    (by nlinarith only [hk,mul_le_mul_of_nonneg_left gap hk'])
  linarith only [h,(drift_bounds hk' hH hx).1,(drift_bounds hk' hJ (by linarith : 3/16 ≤ y)).2]

lemma cycle {k H₁ H₂ H₃ y : ℝ} (hk : 8192 ≤ k)
    (h₁ : |H₁| ≤ 1 / 32) (h₂ : |H₂| ≤ 1 / 32) (h₃ : |H₃| ≤ 1 / 32)
    (hlo : 1 / 4 ≤ y) (hhi : y ≤ 3 / 4) :
    let y₁ := next k H₁ y
    let y₂ := next k H₂ y₁
    let y₃ := next k H₃ y₂
    y₁ ≤ -(3 / 16) ∧ 3 / 16 ≤ y₂ ∧ 1 / 4 ≤ y₃ ∧ y₃ ≤ 3 / 4 := by
  let A := drift k H₁ y
  let u := 1 - y - A
  let B := drift k (-H₂) u
  let v := y + 1 + A - B
  let C := drift k H₃ v
  have hy : 3/16 ≤ y := by linarith
  obtain ⟨hA, hA'⟩ : 0 ≤ A ∧ A ≤ 1/64 := drift_small hk h₁ hy
  have hu : 3/16 ≤ u := by dsimp only [u]; linarith
  have hn₂ : |-H₂| ≤ 1/32 := by rwa [abs_neg]
  obtain ⟨hB, hB'⟩ : 0 ≤ B ∧ B ≤ 1/64 := drift_small hk hn₂ hu
  have hvy : y ≤ v := by dsimp only [v]; linarith
  have hv := hy.trans hvy
  obtain ⟨hC, hC'⟩ : 0 ≤ C ∧ C ≤ 1/64 := drift_small hk h₃ hv
  have e₁ : next k H₁ y = -u := by rw [next_pos]; change y - 1 + A = -u; dsimp only [u]; ring
  have e₂ : next k H₂ (-u) = v := by
    rw [next_neg]; change -u + 2 - B = v; dsimp only [u, v]; ring
  have e₃ : next k H₃ v = y + A - B + C := by
    rw [next_pos]; change v - 1 + C = _; dsimp only [v]; ring
  dsimp only
  rw [e₁, e₂, e₃]
  refine ⟨by linarith, hv, ?_, ?_⟩
  · by_contra! below
    have gap : y+1/8 ≤ u := by dsimp only [u]; linarith
    have inward : 2*B ≤ A := drift_separated hk h₁ hn₂ hy gap
    linarith
  · by_contra! above
    have gap : u+1/8 ≤ y := by dsimp only [u]; linarith
    have left : 2*A ≤ B := drift_separated hk hn₂ h₁ hu gap
    have right : 2*C ≤ B := drift_separated hk hn₂ h₃ hu (gap.trans hvy)
    linarith

lemma trace {k : ℝ} (hk : 8192 ≤ k) (H y : ℕ → ℝ) (K : ℕ) (hy : y 0 = 1 / 2)
    (hH : ∀ j < 3 * K, |H j| ≤ 1 / 32)
    (hs : ∀ j < 3 * K, y (j + 1) = next k (H j) (y j)) :
    ∀ j ≤ 3 * K, 3 / 16 ≤ |y j| := by
  have block (i : ℕ) (hi : i < K) (hl : 1/4 ≤ y (3*i)) (hr : y (3*i) ≤ 3/4) :
      y (3*i+1) ≤ -(3/16) ∧ 3/16 ≤ y (3*i+2) ∧
        1/4 ≤ y (3*(i+1)) ∧ y (3*(i+1)) ≤ 3/4 := by
    have result := cycle hk (hH (3*i) (by omega)) (hH (3*i+1) (by omega))
      (hH (3*i+2) (by omega)) hl hr
    dsimp only at result
    rw [← hs (3*i) (by omega), ← hs (3*i+1) (by omega), ← hs (3*i+2) (by omega)] at result
    simpa only [Nat.mul_add, Nat.mul_one] using result
  have hstart (i : ℕ) (hi : i ≤ K) : 1/4 ≤ y (3*i) ∧ y (3*i) ≤ 3/4 := by
    induction i with
    | zero => simp [hy]; norm_num
    | succ i ih =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      exact (block i (by omega) hl hr).2.2
  intro j hj
  let i := j / 3
  obtain ⟨hl, hr⟩ := hstart i (by dsimp [i]; omega)
  by_cases start : j = 3*i
  · rw [start]
    exact (by norm_num : (3:ℝ)/16 ≤ 1/4) |>.trans (hl.trans (le_abs_self _))
  · have hi : i < K := by dsimp [i] at *; omega
    obtain ⟨first, second, _⟩ := block i hi hl hr
    have phases : j = 3*i+1 ∨ j = 3*i+2 := by dsimp [i] at *; omega
    rcases phases with h | h <;> rw [h]
    · linarith only [first, neg_le_abs (y (3*i+1))]
    · exact second.trans (le_abs_self _)

end LongTails.Proofs.SeparableLogisticOscillation
