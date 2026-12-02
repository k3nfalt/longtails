import LongTails.Proofs.EllSmoothProfiles
import LongTails.Proofs.BitBudgetJets

namespace LongTails.Proofs.BitBudgetProfiles

open LongTails.Proofs.AbcChainProfiles (pos pos_nonneg pos_of_nonneg pos_of_nonpos rr)
open LongTails.Proofs.EllSmoothProfiles

lemma psi_five_sixths : psi (5 / 6) = 5 / 6 := by
  unfold psi
  rw [rc_of_nonneg (by norm_num), rc_of_nonneg (by norm_num), rc_of_nonpos (by norm_num),
    rc_of_nonpos (by norm_num)]
  norm_num

lemma dpsi_sq_le (t : ℝ) : dpsi t ^ 2 ≤ 150 * (1 - psi t) := by
  rcases le_total t (5 / 6) with h | h
  · have h1 : psi t ≤ 5 / 6 := psi_five_sixths ▸ psi_monotone h
    have h2 := dpsi_nonneg t
    have h3 := dpsi_le t
    nlinarith
  · rcases le_total t 1 with h4 | h4
    · have key : 150 * (1 - psi t) - dpsi t ^ 2 = (1 - t) ^ 3 * (5400 - 11664 * (1 - t)) := by
        unfold psi dpsi
        rw [rc_of_nonneg (by linarith), rc_of_nonneg (by linarith), rc_of_nonneg (by linarith),
          rc_of_nonpos (by linarith), rr_of_nonneg (by linarith), rr_of_nonneg (by linarith),
          rr_of_nonneg (by linarith), rr_of_nonpos (by linarith)]
        ring
      have hpos : 0 ≤ (1 - t) ^ 3 * (5400 - 11664 * (1 - t)) :=
        mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
      linarith
    · rw [dpsi_of_ge h4, psi_of_ge h4]
      norm_num

lemma rr_le_of_le_one {x : ℝ} (hx : x ≤ 1) : rr x ≤ 1 / 2 := by
  rcases le_total x 0 with h | h
  · rw [rr_of_nonpos h]; norm_num
  · rw [rr_of_nonneg h]; nlinarith

lemma pos_le_of_le_one {x : ℝ} (hx : x ≤ 1) : pos x ≤ 1 := by
  rcases le_total x 0 with h | h
  · rw [pos_of_nonpos h]; norm_num
  · rw [pos_of_nonneg h]; exact hx

lemma rc_le_of_le_one {x : ℝ} (hx : x ≤ 1) : rc x ≤ 1 / 6 := by
  rcases le_total x 0 with h | h
  · rw [rc_of_nonpos h]; norm_num
  · rw [rc_of_nonneg h]
    have : x ^ 3 ≤ 1 := pow_le_one₀ h hx
    linarith

lemma rc_nonneg (x : ℝ) : 0 ≤ rc x := by
  unfold rc
  have := pos_nonneg x
  positivity

lemma rr_mono {x y : ℝ} (h : x ≤ y) : rr x ≤ rr y := by
  rcases le_total x 0 with hx | hx
  · rw [rr_of_nonpos hx]; exact rr_nonneg y
  · rw [rr_of_nonneg hx, rr_of_nonneg (hx.trans h)]
    nlinarith

noncomputable def isq (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

noncomputable def isq' (x : ℝ) : ℝ := -isq x / (2 * x)

noncomputable def isq'' (x : ℝ) : ℝ := 3 * isq x / (4 * x ^ 2)

lemma isq_pos {x : ℝ} (hx : 0 < x) : 0 < isq x := inv_pos.mpr (Real.sqrt_pos.mpr hx)

lemma isq_sq {x : ℝ} (hx : 0 < x) : isq x ^ 2 * x = 1 := by
  unfold isq
  rw [inv_pow, Real.sq_sqrt hx.le]
  exact inv_mul_cancel₀ hx.ne'

lemma isq_le_one {x : ℝ} (hx : 1 ≤ x) : isq x ≤ 1 := by
  have h0 : 0 < x := by linarith
  have h1 := isq_sq h0
  have h2 := isq_pos h0
  by_contra h
  push Not at h
  nlinarith [mul_pos h2 h2]

lemma isq_mul_sqrt {x : ℝ} (hx : 0 < x) : isq x * Real.sqrt x = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne'

lemma isq_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt isq (isq' x) x := by
  have hs := Real.sqrt_pos.mpr hx
  have h := (Real.hasDerivAt_sqrt hx.ne').inv hs.ne'
  refine h.congr_deriv ?_
  unfold isq' isq
  rw [Real.sq_sqrt hx.le]
  field_simp

lemma isq'_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt isq' (isq'' x) x := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
  have h : HasDerivAt (fun y => -isq y / (2 * y))
      ((-isq' x * (2 * x) - -isq x * (2 * 1)) / (2 * x) ^ 2) x :=
    ((isq_hasDerivAt hx).neg).div h2 (by positivity)
  refine h.congr_deriv ?_
  unfold isq'' isq'
  field_simp
  ring

lemma sqrt_hasDerivAt' {x : ℝ} (hx : 0 < x) : HasDerivAt Real.sqrt (isq x / 2) x := by
  refine (Real.hasDerivAt_sqrt hx.ne').congr_deriv ?_
  unfold isq
  field_simp

lemma half_isq_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => isq y / 2) (isq' x / 2) x :=
  (isq_hasDerivAt hx).div_const 2

lemma sqrt_one_add_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A : ℝ} (hA : 0 ≤ A)
    (h : |a - b| ≤ A * (Real.sqrt a + Real.sqrt b)) :
    |Real.sqrt (1 + a) - Real.sqrt (1 + b)| ≤ A := by
  have h1 : Real.sqrt a ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt b ≤ Real.sqrt (1 + b) := Real.sqrt_le_sqrt (by linarith)
  have p1 : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr (by linarith)
  have p2 : 0 < Real.sqrt (1 + b) := Real.sqrt_pos.mpr (by linarith)
  have s1 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have s2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have key : |Real.sqrt (1 + a) - Real.sqrt (1 + b)| * (Real.sqrt (1 + a) + Real.sqrt (1 + b)) =
      |a - b| := by
    rw [← abs_of_pos (add_pos p1 p2), ← abs_mul]
    congr 1
    nlinarith
  have hsum : A * (Real.sqrt a + Real.sqrt b) ≤ A * (Real.sqrt (1 + a) + Real.sqrt (1 + b)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have hfin : |Real.sqrt (1 + a) - Real.sqrt (1 + b)| * (Real.sqrt (1 + a) + Real.sqrt (1 + b)) ≤
      A * (Real.sqrt (1 + a) + Real.sqrt (1 + b)) := by rw [key]; linarith
  exact le_of_mul_le_mul_right hfin (add_pos p1 p2)

lemma radial_bound {lam Lam q s r n g : ℝ} (hlam : 0 < lam) (hLam : 3 * lam ≤ Lam)
    (hq : q < 1 / 2) (hr : 0 < r) (hrn : r ^ 2 * (1 + n ^ 2) = 1) (hn : 0 ≤ n)
    (hqs : q = s * r) (hqn : q ^ 2 ≤ n ^ 2 * r ^ 2)
    (hu : |lam * s - Lam * r * (1 - q ^ 2)| ≤ g)
    (hz : |lam * n ^ 2 - Lam * q * r ^ 2| ≤ g * n) : lam / 3 ≤ g := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hr1 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg n]
  have hr1' : r ≤ 1 := by nlinarith
  have hL0 : 0 < Lam := by linarith
  have hu' := abs_le.mp hu
  have hz' := abs_le.mp hz
  have hg : 0 ≤ g := (abs_nonneg _).trans hu
  rcases le_or_gt q 0 with hq0 | hq0
  · rcases le_or_gt 1 n with hn1 | hn1
    · have h1 : lam * n ^ 2 ≤ g * n := by
        have : 0 ≤ Lam * (-q) * r ^ 2 := by
          apply mul_nonneg (mul_nonneg hL0.le (by linarith)) hr2.le
        nlinarith
      have h2 : lam * n ≤ g := by
        have hn0 : 0 < n := by linarith
        have : lam * n * n ≤ g * n := by nlinarith
        exact le_of_mul_le_mul_right this hn0
      nlinarith
    · have hs : s ≤ 0 := by
        by_contra hh
        push Not at hh
        have := mul_pos hh hr
        linarith
      have hr2' : 1 / 2 < r ^ 2 := by nlinarith
      have hq2 : r ^ 2 ≤ 1 - q ^ 2 := by nlinarith
      have h1 : Lam * r * r ^ 2 ≤ g := by
        have h3 : Lam * r * r ^ 2 ≤ Lam * r * (1 - q ^ 2) :=
          mul_le_mul_of_nonneg_left hq2 (by positivity)
        have h4 : 0 ≤ lam * (-s) := mul_nonneg hlam.le (by linarith)
        linarith
      have hr3 : 1 / 2 ≤ r := by nlinarith
      have h5 : (1 : ℝ) / 4 ≤ r * r ^ 2 := by nlinarith
      have h6 : Lam * (1 / 4) ≤ Lam * (r * r ^ 2) := mul_le_mul_of_nonneg_left h5 hL0.le
      nlinarith
  · have hq2 : (3 : ℝ) / 4 ≤ 1 - q ^ 2 := by nlinarith
    rcases le_or_gt (4 / 3 * lam) (Lam * r ^ 2) with hc | hc
    · have h1 : Lam * r * (1 - q ^ 2) - lam * s ≤ g := by linarith
      have h2 : r * (Lam * r * (1 - q ^ 2) - lam * s) ≤ r * g := mul_le_mul_of_nonneg_left h1 hr.le
      have h3 : r * (Lam * r * (1 - q ^ 2) - lam * s) = Lam * r ^ 2 * (1 - q ^ 2) - lam * q := by
        rw [hqs]; ring
      have h4 : 3 / 4 * (Lam * r ^ 2) ≤ Lam * r ^ 2 * (1 - q ^ 2) := by
        have := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ Lam * r ^ 2)
        linarith
      have h5 : lam * q ≤ lam / 2 := by nlinarith
      have h6 : lam / 2 ≤ r * g := by linarith
      have h7 : r * g ≤ g := by nlinarith
      linarith
    · have hr3 : r ^ 2 < 4 / 9 := by
        by_contra hh
        push Not at hh
        have e1 : 3 * lam * r ^ 2 ≤ Lam * r ^ 2 := mul_le_mul_of_nonneg_right hLam hr2.le
        have e2 : 3 * lam * (4 / 9) ≤ 3 * lam * r ^ 2 :=
          mul_le_mul_of_nonneg_left hh (by linarith)
        linarith
      have hn2 : 5 / 4 < n ^ 2 := by
        by_contra hh
        push Not at hh
        have e1 : r ^ 2 * (1 + n ^ 2) ≤ r ^ 2 * (9 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hr2.le
        linarith
      have h1 : Lam * q * r ^ 2 ≤ 2 / 3 * lam := by
        have e1 : Lam * r ^ 2 * q ≤ Lam * r ^ 2 * (1 / 2) :=
          mul_le_mul_of_nonneg_left hq.le (by positivity)
        have e2 : Lam * q * r ^ 2 = Lam * r ^ 2 * q := by ring
        linarith
      have e3 : lam * (5 / 4) ≤ lam * n ^ 2 := mul_le_mul_of_nonneg_left hn2.le hlam.le
      have h2 : lam * n ^ 2 / 3 ≤ g * n := by linarith [hz'.2]
      have hn0 : 1 < n := by
        by_contra hh
        push Not at hh
        have : n ^ 2 ≤ 1 := pow_le_one₀ hn hh
        linarith
      have h3 : lam * n / 3 * n ≤ g * n := by
        have e4 : lam * n / 3 * n = lam * n ^ 2 / 3 := by ring
        linarith
      have h4 : lam * n / 3 ≤ g := le_of_mul_le_mul_right h3 (by linarith)
      have e5 : lam * 1 ≤ lam * n := mul_le_mul_of_nonneg_left hn0.le hlam.le
      linarith

end LongTails.Proofs.BitBudgetProfiles
