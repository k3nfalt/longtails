import LongTails.Algorithms.CoarseValueSearch
import LongTails.Proofs.CoarseValueBlock

open LongTails.Setups.CoarseValueStationarity LongTails.Algorithms.CoarseValueSearch
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CoarseValueBlock

noncomputable section

variable {p : Params} {f : Space p.d → ℝ}

def scaled (p : Params) (f : Space p.d → ℝ) (x : Space p.d) := f x / (stride p * p.ε)

def magnitude (p : Params) (f : Space p.d → ℝ) (x : Space p.d) := ‖gradient f x‖ / p.ε

lemma move_path (hp : spec.valid p) (hg : ∀ y, HasGradientAt f (gradient f y) y)
    (hl : ∀ y z, ‖gradient f y - gradient f z‖ ≤ p.L * ‖y - z‖)
    {x y u : Space p.d} {i a c : ℕ} (hu : 3 * p.ε / 4 < ‖u‖)
    (h : Path (scaled p f) (magnitude p f) x y i a)
    (hc : c = 0 → ‖u - gradient f y‖ ≤ p.ε / 8) :
    Path (scaled p f) (magnitude p f) x (move p y u) (i + 1) (a + c) := by
  obtain ⟨hL, he, _⟩ := hp
  have hu0 : 0 < ‖u‖ := by linarith
  have hs : 0 < stride p := by unfold stride; positivity
  have hse : p.L * stride p = p.ε / 8 := by unfold stride; field_simp
  let z := move p y u
  have hd : z - y = -((stride p / ‖u‖) • u) := by unfold z move; abel
  have hz : ‖z - y‖ = stride p := by
    rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hu0.ne']
  have hf := OracleTemplate.Gradient.smooth_upper_bound hg hl y z
  rw [hz] at hf
  have hq : p.L / 2 * stride p ^ 2 = stride p * p.ε / 16 := by
    linear_combination stride p / 2 * hse
  have hm : magnitude p f y * (stride p * p.ε) = ‖gradient f y‖ * stride p := by
    unfold magnitude
    field_simp
  apply Path.step h
  · unfold magnitude
    rw [← sub_div, abs_div, abs_of_pos he, div_le_iff₀ he]
    have hh := (abs_norm_sub_norm_le (gradient f z) (gradient f y)).trans (hl z y)
    rw [hz, hse] at hh
    linarith
  · have hi := real_inner_le_norm (gradient f y) (z - y)
    rw [hz] at hi
    unfold scaled
    rw [div_le_iff₀ (by positivity), add_mul, add_mul, div_mul_cancel₀ _ (by positivity), hm]
    nlinarith
  · intro hzero
    have herr := hc hzero
    have hn := norm_sub_norm_le u (gradient f y)
    have hn' := norm_sub_norm_le (gradient f y) u
    rw [norm_sub_rev] at hn'
    have hi := real_inner_le_norm (u - gradient f y) u
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hi
    have hr : ‖u‖ - p.ε / 8 ≤ ⟪gradient f y, u⟫ / ‖u‖ := by
      rw [le_div_iff₀ hu0]
      nlinarith [mul_le_mul_of_nonneg_right herr hu0.le]
    rw [hd, inner_neg_right, inner_smul_right,
      div_mul_eq_mul_div, mul_div_assoc] at hf
    unfold scaled
    rw [div_le_iff₀ (by positivity), sub_mul, sub_mul, div_mul_cancel₀ _ (by positivity),
      div_mul_eq_mul_div, div_mul_eq_mul_div, hm]
    change f z ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hr hs.le,
      mul_le_mul_of_nonneg_left (show ‖gradient f y‖ ≤ ‖u‖ + p.ε / 8 by linarith) hs.le,
      mul_le_mul_of_nonneg_left hu.le hs.le]

lemma size_pos (p : Params) : 0 < size p := by unfold size width; positivity

lemma large_drop (hp : spec.valid p) : 16 * min p.η p.Δ ≤ dropSize p := by
  obtain ⟨hL, he, hd, hη⟩ := hp
  have hm : 0 ≤ min p.η p.Δ := le_min hη hd
  have hw : Real.sqrt (p.L * min p.η p.Δ) / p.ε ≤ width p := by
    unfold width
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  rw [div_le_iff₀ he] at hw
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
  rw [Real.sq_sqrt (by positivity)] at hs
  unfold dropSize size stride
  push_cast
  field_simp
  nlinarith

end

end LongTails.Proofs.CoarseValueBlock
