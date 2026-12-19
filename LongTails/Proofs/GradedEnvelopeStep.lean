import LongTails.Proofs.GradedEnvelopeEnergy
import LongTails.Proofs.RecursiveEnvelopeGeometry

open scoped RealInnerProductSpace

namespace LongTails.Proofs.GradedEnvelope

open LongTails.Algorithms.GradedEnvelope RecursiveEnvelopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def energy (φ : E → ℝ) (u : E) (s : E × E) : ℝ :=
  2 * φ s.1 + ‖s.2 - u‖ ^ 2

lemma primal {φ : E → ℝ} {D : E → E} {Q θ a : ℝ} (h : Model Q φ D)
    (ht : 0 ≤ θ) (ht1 : θ ≤ 1) {u t w w' y t' G : E}
    (hp : φ ((1 - a) • u) = 0)
    (hy : y = blend θ t w) (hg : D y = -G) (ht' : t' = blend θ t w') :
    2 * φ t' ≤ (1 - θ) * (2 * φ t) - 2 * θ * ⟪G, w' - u⟫ -
      2 * θ * a * ⟪G, u⟫ + Q * θ ^ 2 * ‖w' - w‖ ^ 2 := by
  have hd : t' - y = θ • (w' - w) := by rw [ht', hy]; unfold blend; module
  have hu := h.upper y t'
  have hl := h.lower y t
  have hz := h.lower y ((1 - a) • u)
  rw [hp] at hz
  have he : ⟪D y, t' - y⟫ - (1 - θ) * ⟪D y, t - y⟫ -
      θ * ⟪D y, (1 - a) • u - y⟫ = -θ * ⟪G, w' - u⟫ - θ * a * ⟪G, u⟫ := by
    rw [← inner_smul_right, ← inner_sub_right, ← inner_smul_right, ← inner_sub_right,
      show t' - y - (1 - θ) • (t - y) - θ • ((1 - a) • u - y) =
        θ • (w' - u) + (θ * a) • u by rw [ht']; unfold blend; module,
      hg, inner_neg_left, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  rw [show ‖t' - y‖ ^ 2 = θ ^ 2 * ‖w' - w‖ ^ 2 by
    rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]] at hu
  linarith only [hu, he, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht1),
    mul_le_mul_of_nonneg_left hz ht]

lemma contraction {φ : E → ℝ} {D : E → E} {Q θ a δ : ℝ} (h : Model Q φ D)
    (hθ : 0 < θ) (ht : θ ≤ 1 / 2) (ha : 0 ≤ a) (hat : 16 * a ≤ θ)
    (hQ : Q * θ ^ 2 ≤ 9 / 32) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    {u v : E} (hp : φ ((1 - a) • u) = 0) (s : E × E)
    (hv : ‖v - (u - D (blend θ s.1 s.2))‖ ^ 2 ≤
      a * (1 + δ) * ‖u - D (blend θ s.1 s.2)‖ ^ 2) :
    energy φ u (step θ s v) ≤ (1 - θ) * energy φ u s +
      θ * (a * (1 + 2 * δ) * ‖u‖ ^ 2) := by
  let G := -D (blend θ s.1 s.2)
  let w' := blend θ s.2 v
  have h1 := primal h hθ.le (by linarith : θ ≤ 1) hp (t := s.1) (w := s.2)
    (w' := w') rfl (G := G) (neg_neg _).symm rfl
  have h2 := momentum_identity (u := u) (G := G) (θ := θ) (w := s.2) (v := v) (w' := w') rfl
  have h3 := noise_control ha hδ hd (u := u) (G := G) (v := v) (by
    rw [show v - u - G = v - (u - D (blend θ s.1 s.2)) by unfold G; abel]
    simpa only [G, sub_eq_add_neg] using hv)
  have h4 := dissipation hθ ht hat hQ (sq_nonneg ‖G‖) (sq_nonneg ‖v - w' - G‖)
    (sq_nonneg ‖w' - s.2‖) (gradient_control hθ (by linarith) rfl)
  change 2 * φ (blend θ s.1 w') + ‖w' - u‖ ^ 2 ≤
    (1 - θ) * (2 * φ s.1 + ‖s.2 - u‖ ^ 2) + _
  linarith only [h1, h2, h4, mul_le_mul_of_nonneg_left h3 hθ.le]

def Certified (φ : E → ℝ) (u : E) (a H : ℝ) (s : E × E) : Prop :=
  energy φ u s ≤ a * (1 + H) * ‖u‖ ^ 2 ∧
  ‖s.1 - u‖ ^ 2 ≤ a * (1 + 2 * H) * ‖u‖ ^ 2

lemma advance {φ : E → ℝ} {D : E → E} {Q θ a H δ : ℝ} (h : Model Q φ D)
    (hθ : 0 < θ) (ht : θ ≤ 1 / 2) (ha : 0 ≤ a) (hat : 16 * a ≤ θ)
    (hQ : Q * θ ^ 2 ≤ 9 / 32) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hr : δ ≤ H / 4)
    {u v : E} (hp : φ ((1 - a) • u) = 0) (hφ : ∀ t, 0 ≤ φ t)
    {s : E × E} (hs : Certified φ u a (H * (1 + θ / 2)) s)
    (hv : ‖v - (u - D (blend θ s.1 s.2))‖ ^ 2 ≤
      a * (1 + δ) * ‖u - D (blend θ s.1 s.2)‖ ^ 2) :
    Certified φ u a H (step θ s v) := by
  have ht1 : 0 ≤ 1 - θ := by linarith
  have hH : 0 ≤ H := by linarith
  have h1 := contraction h hθ ht ha hat hQ hδ hd hp s hv
  have he : energy φ u (step θ s v) ≤ a * (1 + H) * ‖u‖ ^ 2 := by
    have hc : (1 - θ) * (1 + H * (1 + θ / 2)) + θ * (1 + 2 * δ) ≤ 1 + H := by
      linarith only [mul_le_mul_of_nonneg_left hr hθ.le, mul_nonneg hθ.le hH,
        mul_nonneg (sq_nonneg θ) hH]
    linarith only [h1, mul_le_mul_of_nonneg_left hs.1 ht1,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ a * ‖u‖ ^ 2 by positivity)]
  refine ⟨he, ?_⟩
  let w' := (step θ s v).2
  have hw : ‖w' - u‖ ^ 2 ≤ a * (1 + H) * ‖u‖ ^ 2 := by
    unfold energy at he
    exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hφ _))).trans he
  change ‖blend θ s.1 w' - u‖ ^ 2 ≤ _
  rw [blend_sq]
  have hc : (1 - θ) * (1 + 2 * (H * (1 + θ / 2))) + θ * (1 + H) ≤ 1 + 2 * H := by
    linarith only [mul_nonneg (sq_nonneg θ) hH]
  linarith only [mul_le_mul_of_nonneg_left hs.2 ht1, mul_le_mul_of_nonneg_left hw hθ.le,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ a * ‖u‖ ^ 2 by positivity),
    mul_nonneg (mul_nonneg hθ.le ht1) (sq_nonneg ‖s.1 - w'‖)]

end LongTails.Proofs.GradedEnvelope
