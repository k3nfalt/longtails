import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

namespace LongTails.Proofs.PlanarSeparatorOscillation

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

lemma drift_small {k H y : ℝ} (hk : 40 ≤ k) (hH : |H| ≤ 1 / 32) (hy : 3 / 16 ≤ y) :
    0 ≤ drift k H y ∧ drift k H y ≤ 1 / 64 := by
  obtain ⟨hl, hu⟩ := drift_bounds (by linarith : 0 ≤ k) hH hy
  have he : (192 : ℝ) ≤ Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5/2)
      (by linarith [Real.exp_one_gt_d9] : 5/2 ≤ Real.exp 1) 6]
  have hkx : 6 ≤ k * (y - 1/32) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ y - 1/32 by linarith)]
  have htail : 192 * tail k (y - 1/32) ≤ 1 := by
    unfold tail
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact he.trans (Real.exp_le_exp.mpr hkx)
  have hp : 0 < tail k (y + 1 / 32) := Real.exp_pos _
  constructor <;> linarith


lemma cycle {k H₁ H₂ H₃ y : ℝ} (hk : 40 ≤ k)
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
  have hk' : 0 ≤ k := by linarith
  have hy : 3 / 16 ≤ y := by linarith
  obtain ⟨hA, hA'⟩ := drift_small hk h₁ hy
  change 0 ≤ A at hA
  change A ≤ 1 / 64 at hA'
  have hu : 3 / 16 ≤ u := by dsimp only [u]; linarith
  have hn₂ : |-H₂| ≤ 1 / 32 := by rwa [abs_neg]
  obtain ⟨hB, hB'⟩ := drift_small hk hn₂ hu
  change 0 ≤ B at hB
  change B ≤ 1 / 64 at hB'
  have hvy : y ≤ v := by dsimp only [v]; linarith
  have hv := hy.trans hvy
  obtain ⟨hC, hC'⟩ := drift_small hk h₃ hv
  change 0 ≤ C at hC
  change C ≤ 1 / 64 at hC'
  have e₁ : next k H₁ y = -u := by rw [next_pos]; change y - 1 + A = -u; dsimp only [u]; ring
  have e₂ : next k H₂ (-u) = v := by
    rw [next_neg]; change -u + 2 - B = v; dsimp only [u, v]; ring
  have e₃ : next k H₃ v = y + A - B + C := by
    rw [next_pos]; change v - 1 + C = _; dsimp only [v]; ring
  dsimp only
  rw [e₁, e₂, e₃]
  refine ⟨by linarith, hv, ?_, ?_⟩
  · by_cases h : y ≤ 3 / 8
    · have hg : 5 / 32 ≤ (u - 1 / 32) - (y + 1 / 32) := by dsimp only [u]; linarith
      have hc := tails_compare (k := k) (l := y + 1 / 32) (r := u - 1 / 32) (C := 6)
        (by nlinarith [mul_le_mul_of_nonneg_left hg hk'])
      have hl := (drift_bounds hk' h₁ hy).1
      have hr := (drift_bounds hk' hn₂ hu).2
      change _ ≤ A at hl
      change B ≤ _ at hr
      linarith
    · linarith
  · by_cases h : 5 / 8 ≤ y
    · have hg : 3 / 16 ≤ (y - 1 / 32) - (u + 1 / 32) := by dsimp only [u]; linarith
      have hc : 12 * tail k (y - 1 / 32) ≤ tail k (u + 1 / 32) := by
        have hh : 4 ≤ k * ((y - 1 / 32) - (u + 1 / 32)) := by
          nlinarith [mul_le_mul_of_nonneg_left hg hk']
        have he : (12 : ℝ) ≤ Real.exp 4 := by
          rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
            (by linarith [Real.exp_one_gt_d9] : 2 ≤ Real.exp 1) 4]
        calc
          _ ≤ Real.exp (k * ((y - 1/32) - (u + 1/32))) * tail k (y - 1/32) :=
            mul_le_mul_of_nonneg_right (he.trans (Real.exp_le_exp.mpr hh)) (Real.exp_pos _).le
          _ = _ := by unfold tail; rw [← Real.exp_add]; congr 1; ring
      have hl := (drift_bounds hk' hn₂ hu).1
      have hr := (drift_bounds hk' h₁ hy).2
      have ht := (drift_bounds hk' h₃ hv).2
      have hv' := tail_anti hk' (show y - 1 / 32 ≤ v - 1 / 32 by linarith)
      change _ ≤ B at hl
      change A ≤ _ at hr
      change C ≤ _ at ht
      linarith
    · linarith


lemma trace {k : ℝ} (hk : 40 ≤ k) (H y : ℕ → ℝ) (K : ℕ) (hy : y 0 = 1 / 2)
    (hH : ∀ j < 3 * K, |H j| ≤ 1 / 32)
    (hs : ∀ j < 3 * K, y (j + 1) = next k (H j) (y j)) :
    ∀ j ≤ 3 * K, 3 / 16 ≤ |y j| := by
  have hstart (i : ℕ) (hi : i ≤ K) : 1 / 4 ≤ y (3 * i) ∧ y (3 * i) ≤ 3 / 4 := by
    induction i with
    | zero => simp [hy]; norm_num
    | succ i ih =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      have hh := cycle hk (hH (3 * i) (by omega)) (hH (3*i+1) (by omega))
        (hH (3*i+2) (by omega)) hl hr
      dsimp only at hh
      rw [← hs (3*i) (by omega), ← hs (3*i+1) (by omega), ← hs (3*i+2) (by omega)] at hh
      exact hh.2.2
  intro j hj
  let i := j / 3
  have hi : i ≤ K := by dsimp [i]; omega
  obtain ⟨hl, hr⟩ := hstart i hi
  by_cases h : j = 3*i
  · rw [h, abs_of_nonneg (by linarith : 0 ≤ y (3*i))]
    linarith
  · have hi' : i < K := by dsimp [i] at *; omega
    have hh := cycle hk (hH (3*i) (by omega)) (hH (3*i+1) (by omega))
      (hH (3*i+2) (by omega)) hl hr
    dsimp only at hh
    rw [← hs (3*i) (by omega), ← hs (3*i+1) (by omega)] at hh
    have hc : j = 3*i+1 ∨ j = 3*i+2 := by dsimp [i] at *; omega
    rcases hc with hj₁ | hj₂
    · rw [hj₁, abs_of_nonpos (by linarith [hh.1] : y (3*i+1) ≤ 0)]
      linarith [hh.1]
    · rw [hj₂, abs_of_nonneg (by linarith [hh.2.1] : 0 ≤ y (3*i+2))]
      exact hh.2.1

end LongTails.Proofs.PlanarSeparatorOscillation
