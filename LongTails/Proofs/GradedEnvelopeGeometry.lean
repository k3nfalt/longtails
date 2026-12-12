import LongTails.Proofs.GradedEnvelopeStep
import LongTails.Proofs.GradedEnvelopeParameters

open scoped RealInnerProductSpace

namespace LongTails.Proofs.GradedEnvelope

open LongTails.Algorithms.GradedEnvelope RecursiveEnvelopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def potential (f : E → ℝ) (ρ a : ℝ) (c p u t : E) : ℝ :=
  ρ * (f (point ρ c t) - f p) + ⟪u, t - (1 - a) • u⟫

lemma potential_model {L ρ a : ℝ} {f : E → ℝ} {g : E → E} (h : Model L f g)
    (hl : 0 < ρ) (c p u : E) :
    Model (L / ρ) (potential f ρ a c p u) (fun t => u - g (point ρ c t)) := by
  have hd (x y : E) : point ρ c y - point ρ c x = -(1 / ρ) • (y - x) := by
    unfold point
    module
  have hi (x y : E) :
      ⟪u, y - (1 - a) • u⟫ = ⟪u, x - (1 - a) • u⟫ + ⟪u, y - x⟫ := by
    rw [← inner_add_right]
    congr 1
    abel
  refine ⟨div_pos h.pos hl, ?_, ?_⟩
  · intro x y
    have hh := h.lower (point ρ c x) (point ρ c y)
    rw [hd, inner_smul_right] at hh
    field_simp at hh
    unfold potential
    rw [hi x y, inner_sub_left]
    linarith
  · intro x y
    have hh := h.upper (point ρ c x) (point ρ c y)
    rw [hd, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hh
    unfold potential
    rw [hi x y, inner_sub_left]
    field_simp at hh ⊢
    linarith

lemma center_point {μ a : ℝ} (hμ : 0 < μ) (ha : a < 1) {c p u : E}
    (hu : u = μ • (c - p)) :
    point ((1 - a) * μ) c ((1 - a) • u) = p := by
  have hh : 0 < 1 - a := sub_pos.mpr ha
  unfold point
  rw [hu, smul_smul, smul_smul, one_div, mul_assoc, inv_mul_cancel₀ (by positivity), one_smul]
  abel

lemma initial {φ : E → ℝ} {D : E → E} {Q b e : ℝ} (h : Model Q φ D)
    (hb : 1 ≤ b) (he : 0 < e) (hQ : Q ≤ 2 * b ^ 2)
    {u : E} (hp : φ ((1 - radiusSq b) • u) = 0)
    (hd : D ((1 - radiusSq b) • u) = 0) :
    Certified φ u (radiusSq b) (slack b e (steps b e)) (0, 0) := by
  obtain ⟨_, _, ha, ha1, _⟩ := weight_bounds hb
  have hs := initial_slack hb he
  have hq := h.upper ((1 - radiusSq b) • u) 0
  rw [hp, hd, inner_zero_left, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hq
  have hsq : (1 - radiusSq b) ^ 2 ≤ 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right h.pos.le hsq).trans hQ) (sq_nonneg ‖u‖)
  have h1 : 2 * b ^ 2 + 1 ≤ radiusSq b * (1 + slack b e (steps b e)) := by
    nlinarith
  have h2 : 1 ≤ radiusSq b * (1 + 2 * slack b e (steps b e)) := by
    nlinarith
  simp only [Certified, energy, zero_sub, norm_neg]
  constructor
  · linarith only [hq, hmul, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)]
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u‖)

lemma descend {f : E → ℝ} {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (ha1 : a ≤ 1 / 32)
    {u c p : E} (hu : u = μ • (c - p)) {s : E × E}
    (hc : Certified (potential f ((1 - a) * μ) a c p u) u a 1 s) :
    f (point ((1 - a) * μ) c s.1) ≤ regularized f μ c p := by
  have hl : 0 < (1 - a) * μ := mul_pos (by linarith) hμ
  have hx : ‖s.1 - u‖ ≤ ‖u‖ / 3 := by
    have hh := mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖u‖)
    nlinarith only [hc.2, hh, norm_nonneg u, sq_nonneg ‖u‖]
  have hi : -‖u‖ ^ 2 / 3 ≤ ⟪u, s.1 - (1 - a) • u⟫ := by
    have h := (real_inner_le_norm u (u - s.1)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev u s.1).le.trans hx) (norm_nonneg u))
    rw [show s.1 - (1 - a) • u = a • u - (u - s.1) by module, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [h, mul_nonneg ha.le (sq_nonneg ‖u‖)]
  have he := hc.1
  unfold energy potential at he
  have hn : ‖u‖ ^ 2 = μ ^ 2 * ‖p - c‖ ^ 2 := by
    rw [hu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev c p]
  apply le_of_mul_le_mul_left _ hl
  unfold regularized
  linarith only [he, hi, sq_nonneg ‖s.2 - u‖, hn, congrArg (a * ·) hn,
    mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖u‖), sq_nonneg ‖u‖]

end LongTails.Proofs.GradedEnvelope
