import LongTails.Proofs.RelativeHessianGate
import LongTails.Proofs.RidgeJets

namespace LongTails.Proofs.SaddleWindow

open RelativeHessianGate

noncomputable section

def arg (m b x : ℝ) := m * (x - b) + 1 / 10

def poly (a l x : ℝ) := a * (x - 3) ^ 2 + l * x

def slope (a l x : ℝ) := 2 * a * (x - 3) + l

def patch (m b a l x : ℝ) := gate (arg m b x) * poly a l x

def first (m b a l x : ℝ) :=
  gateSlope (arg m b x) * m * poly a l x + gate (arg m b x) * slope a l x

def second (m b a l x : ℝ) :=
  gateCurvature (arg m b x) * m ^ 2 * poly a l x +
    2 * gateSlope (arg m b x) * m * slope a l x + gate (arg m b x) * (2 * a)

def third (m b a l x : ℝ) :=
  gateThird (arg m b x) * m ^ 3 * poly a l x +
    3 * gateCurvature (arg m b x) * m ^ 2 * slope a l x +
    3 * gateSlope (arg m b x) * m * (2 * a)

lemma arg_diff (m b x : ℝ) : HasDerivAt (arg m b) m x := by
  have hh := ((((hasDerivAt_id' x).sub_const b).const_mul m).add_const (1 / 10))
  rw [mul_one] at hh
  exact hh

lemma poly_diff (a l x : ℝ) : HasDerivAt (poly a l) (slope a l x) x := by
  convert ((((hasDerivAt_id' x).sub_const 3).pow 2).const_mul a).add
    ((hasDerivAt_id' x).const_mul l) using 1
  · rfl
  unfold slope
  ring

lemma slope_diff (a l x : ℝ) : HasDerivAt (slope a l) (2 * a) x := by
  have hh := ((((hasDerivAt_id' x).sub_const 3).const_mul (2 * a)).add_const l)
  rw [mul_one] at hh
  exact hh

lemma patch_diff (m b a l x : ℝ) : HasDerivAt (patch m b a l) (first m b a l x) x := by
  exact ((gate_hasDerivAt _).comp x (arg_diff m b x)).mul (poly_diff a l x)

lemma first_diff (m b a l x : ℝ) : HasDerivAt (first m b a l) (second m b a l x) x := by
  convert ((((gateSlope_hasDerivAt _).comp x (arg_diff m b x)).mul_const m).mul
    (poly_diff a l x)).add (((gate_hasDerivAt _).comp x (arg_diff m b x)).mul
      (slope_diff a l x)) using 1
  · rfl
  simp only [second, Function.comp_apply]
  ring

lemma second_diff (m b a l x : ℝ) : HasDerivAt (second m b a l) (third m b a l x) x := by
  convert (((((gateCurvature_hasDerivAt _).comp x (arg_diff m b x)).mul_const (m ^ 2)).mul
    (poly_diff a l x)).add (((((gateSlope_hasDerivAt _).comp x (arg_diff m b x)).const_mul
      2).mul_const m).mul (slope_diff a l x))).add
        (((gate_hasDerivAt _).comp x (arg_diff m b x)).mul_const (2 * a)) using 1
  · rfl
  simp only [third, Function.comp_apply]
  ring

def φ (x : ℝ) := -2 * x + patch 256 3 1 0 x + patch (1/10) 5 (-1) 4 x
def φ₁ (x : ℝ) := -2 + first 256 3 1 0 x + first (1/10) 5 (-1) 4 x
def φ₂ (x : ℝ) := second 256 3 1 0 x + second (1/10) 5 (-1) 4 x
def φ₃ (x : ℝ) := third 256 3 1 0 x + third (1/10) 5 (-1) 4 x

lemma smooth : ContDiff ℝ 3 φ := by
  have h (m b a l : ℝ) : ContDiff ℝ 3 (patch m b a l) :=
    (gate_contDiff.comp (show ContDiff ℝ 3 (arg m b) by unfold arg; fun_prop)).mul
      (show ContDiff ℝ 3 (poly a l) by unfold poly; fun_prop)
  exact (contDiff_const.mul contDiff_id |>.add (h _ _ _ _)).add (h _ _ _ _)

lemma diff (x : ℝ) : HasDerivAt φ (φ₁ x) x := by
  have h : HasDerivAt (fun z : ℝ => -2 * z) (-2) x := by simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-2)
  exact (h.add (patch_diff 256 3 1 0 x)).add (patch_diff _ _ _ _ _)

lemma diff₁ (x : ℝ) : HasDerivAt φ₁ (φ₂ x) x :=
  ((first_diff 256 3 1 0 x).const_add (-2)).add (first_diff _ _ _ _ _)

lemma diff₂ (x : ℝ) : HasDerivAt φ₂ (φ₃ x) x :=
  (second_diff 256 3 1 0 x).add (second_diff _ _ _ _ _)

lemma left {x : ℝ} (h : x ≤ 3) : φ x = -2 * x ∧ φ₁ x = -2 ∧ φ₃ x = 0 := by
  obtain ⟨a,b,c,d⟩ := gate_flat (show arg 256 3 x ≤ 1/10 by unfold arg; linarith)
  obtain ⟨e,f,g,i⟩ := gate_flat (show arg (1/10) 5 x ≤ 1/10 by unfold arg; linarith)
  simp only [φ, φ₁, φ₃, patch, first, third, a,b,c,d,e,f,g,i]
  norm_num

lemma right {x : ℝ} (h : 6 ≤ x) : φ x = 2 * x ∧ φ₁ x = 2 ∧ φ₃ x = 0 := by
  obtain ⟨a,b,c,d⟩ := gate_saturated (show 1/5 ≤ arg 256 3 x by unfold arg; linarith)
  obtain ⟨e,f,g,i⟩ := gate_saturated (show 1/5 ≤ arg (1/10) 5 x by unfold arg; linarith)
  simp only [φ, φ₁, φ₃, patch, first, third, poly, slope, a,b,c,d,e,f,g,i]
  norm_num
  all_goals ring


lemma floor_bound (x : ℝ) : -16 ≤ φ x := by
  by_cases h : 6 ≤ x
  · rw [(right h).1]
    linarith
  have h₁ : 0 ≤ patch 256 3 1 0 x :=
    mul_nonneg (gate_bounds _).1 (by simp [poly, sq_nonneg])
  have h₂ : 0 ≤ patch (1/10) 5 (-1) 4 x := by
    by_cases hx : x ≤ 5
    · rw [patch, (gate_flat (show arg (1/10) 5 x ≤ 1/10 by unfold arg; linarith)).1, zero_mul]
    exact mul_nonneg (gate_bounds _).1 (by unfold poly; nlinarith)
  unfold φ
  linarith

lemma third_bound {m b a l x : ℝ} (hm : |m| ≤ 256) (ha : |a| ≤ 1)
    (hl : |l| ≤ 4) (hx : 3 ≤ x) (hx' : x ≤ 6) :
    |third m b a l x| ≤ 2 ^ 58 := by
  have hu : |x - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have hx₀ : |x| ≤ 6 := by rwa [abs_of_nonneg (by linarith : 0 ≤ x)]
  have hp : |poly a l x| ≤ 33 := by
    unfold poly
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_pow, abs_mul]
    exact le_trans (b := (1 : ℝ) * 3 ^ 2 + 4 * 6) (by gcongr) (by norm_num)
  have hs : |slope a l x| ≤ 10 := by
    unfold slope
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact le_trans (b := |(2 : ℝ)| * 1 * 3 + 4) (by gcongr) (by norm_num)
  obtain ⟨h₁,h₂,h₃⟩ := gate_jet_bounds (arg m b x)
  unfold third
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_trans (b := (2:ℝ)^24 * 256^3 * 33 + 3 * 2^24 * 256^2 * 10 +
    3 * 2^24 * 256 * (2 * 1)) (by gcongr) (by norm_num)

lemma control (x : ℝ) : |φ₃ x| ≤ 2 ^ 60 ∧ (φ₃ x = 0 ∨ 1 ≤ |φ₁ x|) := by
  rcases le_or_gt x 3 with h | h
  · simp [(left h).2.2]
  rcases le_or_gt 6 x with h' | h'
  · simp [(right h').2.2]
  constructor
  · unfold φ₃
    refine (abs_add_le _ _).trans ?_
    linarith [third_bound (m := 256) (b := 3) (a := 1) (l := 0) (by norm_num) (by norm_num)
      (by norm_num) h.le h'.le, third_bound (m := 1/10) (b := 5) (a := -1) (l := 4)
      (by norm_num) (by norm_num) (by norm_num) h.le h'.le]
  by_cases hf : x ≤ 5
  · obtain ⟨a,b,c,d⟩ := gate_flat (show arg (1/10) 5 x ≤ 1/10 by unfold arg; linarith)
    by_cases hi : 1/5 ≤ arg 256 3 x
    · obtain ⟨_, e,f,g⟩ := gate_saturated hi
      left
      simp only [φ₃, third, b,c,d,e,f,g]
      ring
    right
    have hu : x - 3 ≤ 1/2560 := by unfold arg at hi; linarith
    have hv : gateSlope (arg 256 3 x) ≤ 7000 := by
      have hh := (le_abs_self _).trans (spline_bound (t := 40 * arg 256 3 x - 4)
        (by unfold arg; linarith) (by linarith) 3)
      unfold gateSlope
      linarith
    have hw := mul_le_mul hv (pow_le_pow_left₀ (by linarith : 0 ≤ x - 3) hu 2)
      (sq_nonneg _) (by norm_num)
    have hg := mul_le_mul (gate_bounds (arg 256 3 x)).2 hu (by linarith) zero_le_one
    apply le_trans _ (neg_le_abs _)
    simp only [φ₁, first, poly, slope, a,b]
    linarith
  obtain ⟨a,b,_,_⟩ := gate_saturated (show 1/5 ≤ arg 256 3 x by unfold arg; linarith)
  right
  have hpos := mul_nonneg (gateSlope_nonneg (arg (1/10) 5 x))
    (show 0 ≤ poly (-1) 4 x by unfold poly; nlinarith)
  have hneg := mul_le_mul_of_nonpos_right (gate_bounds (arg (1/10) 5 x)).2
    (show slope (-1) 4 x ≤ 0 by unfold slope; linarith)
  apply le_trans _ (le_abs_self _)
  simp only [φ₁, first, a,b]
  unfold slope at *
  linarith

end

end LongTails.Proofs.SaddleWindow
