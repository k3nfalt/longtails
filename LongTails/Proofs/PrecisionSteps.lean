import LongTails.Algorithms.PrecisionRecovery
import LongTails.Proofs.CorruptedFirstOrderEstimates

open scoped RealInnerProductSpace
open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

structure Model (p : Params) where
  f : Space p.d → ℝ
  g : Space p.d → Space p.d
  l : ℝ
  hL : 0 < p.L
  he : 0 < p.ε
  hd : 0 ≤ p.Δ
  hv : 0 ≤ p.η
  grad : ∀ x, HasGradientAt f (gradient f x) x
  lip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖
  err : ∀ x, ‖g x - gradient f x‖ ≤ p.ε / 8
  low : ∀ x, l ≤ f x
  gap : f p.x0 - l ≤ p.Δ

variable {p : Params} (m : Model p)

def Model.F (x : Space p.d) := scale p (m.f x - m.l)
def Model.G (x : Space p.d) := ‖gradient m.f x‖ / p.ε

lemma Model.Fpos (x : Space p.d) : 0 ≤ m.F x :=
  div_nonneg (mul_nonneg m.hL.le (sub_nonneg.mpr (m.low x))) (sq_nonneg _)

lemma Model.bound : m.F p.x0 ≤ scale p p.Δ :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m.gap m.hL.le) (sq_nonneg _)

lemma Model.Gpos (x : Space p.d) : 0 ≤ m.G x := div_nonneg (norm_nonneg _) m.he.le

lemma Model.self (x : Space p.d) : m.G x ^ 2 ≤ 2 * m.F x := by
  let u := gradient m.f x
  have hL := m.hL
  have he := m.he
  have hs := Gradient.smooth_upper_bound m.grad m.lip x (x - (1 / p.L) • u)
  rw [show x - (1 / p.L) • u - x = -((1 / p.L) • u) by abel,
    inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)] at hs
  have h := (m.low _).trans hs
  unfold G F scale
  dsimp [u] at h
  field_simp at h ⊢
  linarith

lemma Model.step (x u : Space p.d) (hu : 3 * p.ε / 4 < ‖u‖) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1) :
    let y := move p r x u
    |m.G y - m.G x| ≤ r ∧
    m.F y ≤ m.F x + r * (1 + m.G x) / 4 ∧
    (u = m.g x → m.F y ≤ m.F x - r * (1 + m.G x) / 32) := by
  let y := move p r x u
  let t := r * p.ε / (4 * p.L)
  have hL := m.hL
  have he := m.he
  have hu0 : 0 < ‖u‖ := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hvec : y - x = -((t / ‖u‖) • u) := by
    unfold y move t
    rw [div_div]
    abel
  have hnorm : ‖y - x‖ = t := by
    rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hu0.ne']
  have hs := Gradient.smooth_upper_bound m.grad m.lip x y
  rw [hnorm] at hs
  refine ⟨?_, ?_, ?_⟩
  · change |m.G y - m.G x| ≤ r
    unfold Model.G
    rw [← sub_div, abs_div, abs_of_pos he, div_le_iff₀ he]
    refine (abs_norm_sub_norm_le _ _).trans ((m.lip y x).trans ?_)
    rw [hnorm]
    unfold t
    field_simp
    linarith [mul_pos hr he]
  · have hc := real_inner_le_norm (gradient m.f x) (y - x)
    rw [hnorm] at hc
    have hh : m.f y ≤ m.f x + ‖gradient m.f x‖ * t + p.L / 2 * t ^ 2 := by linarith
    change m.F y ≤ _
    unfold Model.F Model.G scale
    unfold t at hh
    field_simp at hh ⊢
    nlinarith [mul_nonneg (sq_nonneg p.ε) (show 0 ≤ 2 * r - r ^ 2 by nlinarith)]
  · intro heq
    have herr : ‖u - gradient m.f x‖ ≤ p.ε / 8 := heq.symm ▸ m.err x
    have hv := norm_sub_le (u : Space p.d) (u - gradient m.f x)
    rw [sub_sub_cancel] at hv
    have hc := real_inner_le_norm (u - gradient m.f x) u
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hc
    have ha : (p.ε + ‖gradient m.f x‖) / 4 * ‖u‖ ≤ ⟪gradient m.f x, u⟫ := by
      nlinarith [mul_le_mul_of_nonneg_right
        (show (p.ε + ‖gradient m.f x‖) / 4 ≤ ‖u‖ - ‖u - gradient m.f x‖ by
          linarith) hu0.le]
    rw [hvec, inner_neg_right, inner_smul_right] at hs
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ t / ‖u‖ by positivity)
    rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hu0.ne'] at hb
    have hh : m.f y ≤ m.f x - t * ((p.ε + ‖gradient m.f x‖) / 4) + p.L / 2 * t ^ 2 := by
      linarith
    change m.F y ≤ _
    unfold Model.F Model.G scale
    unfold t at hh
    field_simp at hh ⊢
    nlinarith [mul_nonneg (sq_nonneg p.ε) (show 0 ≤ r - r ^ 2 by nlinarith),
      mul_nonneg (mul_pos hr he).le (norm_nonneg (gradient m.f x))]

end

end LongTails.Proofs.PrecisionRecovery
