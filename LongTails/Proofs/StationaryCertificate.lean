import LongTails.Algorithms.StationaryReadout
import LongTails.Proofs.GdConvex

namespace LongTails.Proofs.StationaryReadout

open LongTails.Setups.DeterministicStationarity3D LongTails.Algorithms.StationaryReadout
open OracleTemplate
open scoped RealInnerProductSpace

noncomputable section

def sample (f : Point → ℝ) (x : Point) : Reading := ⟨x, f x, gradient f x⟩

variable {f : Point → ℝ} {x₀ : Point}

lemma upper (hf : Admissible x₀ f) (x z : Point) :
    f z ≤ (sample f x).low + ‖z - (sample f x).back‖ ^ 2 / 2 := by
  have h := Gradient.smooth_upper_bound (L := 1)
    (fun x => (hf.1 x).hasGradientAt) (by simpa using hf.2.1) x z
  simp only [sample, Reading.low, Reading.back]
  rw [show z - (x - gradient f x) = z - x + gradient f x by module,
    norm_add_sq_real, real_inner_comm (gradient f x)]
  linarith

lemma lower (hf : Admissible x₀ f) (x z : Point) :
    (sample f x).high - ‖z - (sample f x).front‖ ^ 2 / 2 ≤ f z := by
  have hm (x : Point) : HasGradientAt (fun z => -f z) (-gradient f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hf.1 x).hasGradientAt.hasFDerivAt.neg
  have hl (x y : Point) : ‖-gradient f x - -gradient f y‖ ≤ 1 * ‖x - y‖ := by
    rw [neg_sub_neg, norm_sub_rev, one_mul]
    exact hf.2.1 x y
  have h := Gradient.smooth_upper_bound hm hl x z
  simp only [sample, Reading.high, Reading.front]
  rw [show z - (x + gradient f x) = z - x - gradient f x by module,
    norm_sub_sq_real, real_inner_comm (gradient f x)]
  rw [inner_neg_left] at h
  linarith

lemma consistent (hf : Admissible x₀ f) (x y : Point) :
    0 ≤ slack (sample f x) (sample f y) := by
  let a := (sample f x).front
  let b := (sample f y).back
  let z := (1/2:ℝ) • (a + b)
  have hl := lower hf x z
  have hu := upper hf y z
  rw [show z - (sample f x).front = -((1/2:ℝ) • (a-b)) by change z - a = _; unfold z; module] at hl
  rw [show z - (sample f y).back = (1/2:ℝ) • (a-b) by change z - b = _; unfold z; module] at hu
  norm_num [norm_smul] at hl hu
  change 0 ≤ (sample f y).low - (sample f x).high + ‖a - b‖ ^ 2 / 4
  linarith

lemma floor_bound (hf : Admissible x₀ f) (x : Point) :
    f x₀ - 1 ≤ (sample f x).low := by
  have h := upper hf x (sample f x).back
  rw [sub_self, norm_zero] at h
  linarith [hf.2.2 (sample f x).back]

lemma combine (a b k : Reading) (q : ℝ) (hy : k.x = candidate a b q) :
    2 * (q * slack a k + (1-q) * slack b k + slack k b) =
      2 * q * slack a b - ‖k.g - offset a b q‖ ^ 2 := by
  simp only [slack, Reading.high, Reading.low, Reading.front, Reading.back, hy, candidate,
    offset, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_right, real_inner_comm]
  ring

lemma norm_score (c h : Point) {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    ‖h‖ ^ 2 ≤ ‖c‖ ^ 2 / r + ‖h - c‖ ^ 2 / (1 - r) := by
  have h0 := sq_nonneg ‖r • h - c‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    real_inner_smul_left] at h0
  rw [norm_sub_sq_real]
  have hp := sub_pos.mpr hs
  field_simp
  nlinarith

lemma certified (hf : Admissible x₀ f) (x y : Point) {q r : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < 1) :
    ‖gradient f (candidate (sample f x) (sample f y) q)‖ ^ 2 ≤
      score (sample f x) (sample f y) q r := by
  let z := candidate (sample f x) (sample f y) q
  unfold score
  apply (norm_score (offset (sample f x) (sample f y) q) _ hr hr').trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr'.le)
  have he := combine (sample f x) (sample f y) (sample f z) q rfl
  change ‖(sample f z).g - offset (sample f x) (sample f y) q‖ ^ 2 ≤ _
  linarith [mul_nonneg hq (consistent hf x z),
    mul_nonneg (sub_nonneg.mpr hq') (consistent hf y z), consistent hf z y]

lemma pair_drop (a b : Reading) {e : ℝ} (hb : b.x = advance a)
    (hg : e ^ 2 < ‖a.g‖ ^ 2) (hh : e ^ 2 < ‖b.g‖ ^ 2)
    (hp : e ^ 2 < score b a (61/100) (43/100)) (hq : 0 ≤ slack a b) :
    100831 / 100000 * e ^ 2 < a.v - b.v := by
  have hs : b.front - a.back = b.g - (47/100:ℝ) • a.g := by
    unfold Reading.front Reading.back
    rw [hb]
    unfold advance
    module
  have ht : a.front - b.back = (247/100:ℝ) • a.g + b.g := by
    unfold Reading.front Reading.back
    rw [hb]
    unfold advance
    module
  simp only [score, slack, Reading.low, Reading.high, offset, hs, ht,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_right, real_inner_comm] at hp hq hg hh
  ring_nf at hp hq
  linarith only [hp, hq, hg, hh, sq_nonneg e]

lemma block_drop (a b c : Reading) {e : ℝ} (hb : b.x = advance a)
    (hc : c.x = extend a b)
    (ha' : e ^ 2 < ‖a.g‖ ^ 2) (hb' : e ^ 2 < ‖b.g‖ ^ 2) (hc' : e ^ 2 < ‖c.g‖ ^ 2)
    (hp₁ : e ^ 2 < score b a (61/100) (43/100)) (hq₁ : e ^ 2 < score c b (61/100) (43/100))
    (hp₂ : 0 ≤ slack a b) (hq₂ : 0 ≤ slack b c) (hac : 0 ≤ slack a c) :
    2 * (100955 / 100000) * e ^ 2 < a.v - c.v := by
  have h₁ : b.front - a.back = b.g - (47/100:ℝ) • a.g := by
    unfold Reading.front Reading.back
    rw [hb]
    unfold advance
    module
  have h₂ : a.front - b.back = (247/100:ℝ) • a.g + b.g := by
    unfold Reading.front Reading.back
    rw [hb]
    unfold advance
    module
  have h₃ : c.front - b.back = c.g - (45/100:ℝ) • b.g - (1/20:ℝ) • a.g := by
    unfold Reading.front Reading.back
    rw [hc]
    unfold extend
    module
  have h₄ : b.front - c.back = (245/100:ℝ) • b.g + c.g + (1/20:ℝ) • a.g := by
    unfold Reading.front Reading.back
    rw [hc]
    unfold extend
    module
  have h₅ : a.front - c.back =
      (252/100:ℝ) • a.g + (145/100:ℝ) • b.g + c.g := by
    unfold Reading.front Reading.back
    rw [hc]
    unfold extend
    rw [hb]
    unfold advance
    module
  simp only [score, slack, Reading.low, Reading.high, offset, h₁, h₂, h₃, h₄, h₅,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_right, real_inner_comm] at hp₁ hp₂ hq₁ hq₂ hac ha' hb' hc'
  ring_nf at hp₁ hp₂ hq₁ hq₂ hac
  linarith only [hp₁, hp₂, hq₁, hq₂, hac, ha', hb', hc', sq_nonneg e]

lemma final_drop (hf : Admissible x₀ f) (x : Point) {e : ℝ}
    (hg : e ^ 2 < ‖gradient f x‖ ^ 2)
    (hh : e ^ 2 < ‖gradient f (x - (15/13:ℝ) • gradient f x)‖ ^ 2) :
    1269799 / 1000000 * e ^ 2 < f x - (f x₀ - 1) := by
  let y := x - (15/13:ℝ) • gradient f x
  have hp := consistent hf x y
  have hq := consistent hf y x
  have hl := floor_bound hf y
  have ha : (sample f x).front - (sample f y).back =
      (28/13:ℝ) • gradient f x + gradient f y := by
    simp only [sample, Reading.front, Reading.back, y]
    module
  have hb : (sample f y).front - (sample f x).back =
      gradient f y - (2/13:ℝ) • gradient f x := by
    simp only [sample, Reading.front, Reading.back, y]
    module
  change e ^ 2 < ‖gradient f y‖ ^ 2 at hh
  unfold slack at hp hq
  rw [ha] at hp
  rw [hb] at hq
  simp only [sample, Reading.low, Reading.high,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm] at hp hq hl hg hh
  linarith only [hp, hq, hl, hg, hh, sq_nonneg e]

end

end LongTails.Proofs.StationaryReadout
