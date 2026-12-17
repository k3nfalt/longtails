import LongTails.Proofs.SparseEnvelopeTrajectory

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SparseEnvelope

open OracleTemplate RecursiveEnvelopeGeometry RecursiveEnvelopeExecution SharpDistanceGeometry
open LongTails.Algorithms.SparseEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma radius_lower {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 4) (c x : E) :
    ‖x‖ ^ 2 / 2 - 2 * a * ‖c‖ ^ 2 ≤ radius a c x := by
  have h := pair_bound c (-x)
  rw [norm_neg, ← sub_eq_add_neg] at h
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left h ha,
    mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖x‖)]

lemma recovery_geometry {t F : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) {c x z : E}
    (hU : energy t (t / 32) F c x z ≤ t / 32 * ‖c‖ ^ 2)
    (hW : radius (t / 32) c x ≤ t / 32 * ‖c‖ ^ 2) :
    F + ‖x‖ ^ 2 / 2 ≤ ‖x - c‖ ^ 2 / 2 := by
  have hz := radius_lower (a := t / 32) (by positivity) (by linarith) c z
  have hx := radius_lower (a := t / 32) (by positivity) (by linarith) c x
  have hc := pair_bound (x - c) (-x)
  rw [show x - c + -x = -c by abel, norm_neg, norm_neg] at hc
  unfold energy at hU
  linarith only [hz, hx, hc, hU, hW, mul_nonneg ht.le (sq_nonneg ‖x - z‖),
    mul_le_mul_of_nonneg_right ht1 (sq_nonneg ‖c‖), sq_nonneg ‖c‖, sq_nonneg ‖z‖]

lemma inner_accuracy [CompleteSpace E] {q t μ : ℝ} {B : ℕ} {f : E → ℝ} {g : E → E}
    (ht : Tuning q t B) (hm : Model (q * μ) f g) (hμ : 0 < μ)
    {C : ℕ → ℕ} (child : (i : ℕ) → E → QueryPlan E E E (C i))
    (reply : ℕ → E → E)
    (hc : ∀ i y k, Accurate t i (g y) (evalAt reply (child i y) k)) (c : E) (k m : ℕ) :
    let x := (evalAt reply (prefixPlan child t μ c (B + m)) k).1
    Accurate t m (envelopeField g μ c) (μ • (c - x)) ∧ f x ≤ envelope f g μ c := by
  let p := prox g μ c
  let s := evalAt reply (prefixPlan child t μ c (B + m)) k
  let F := fun x => μ⁻¹ * shifted f g p x
  have hg : ∀ y, c - p + μ⁻¹ • (g y - g p) = μ⁻¹ • g y := by
    intro y
    have he : g p = μ • (c - p) := hm.prox_field hμ c
    rw [smul_sub, he, inv_smul_smul₀ hμ.ne']
    abel
  have h := potential_bound ht (normalize_model hm hμ p) (c := c)
    (by rw [shifted_self, mul_zero]) (by simp) hg child reply hc k (B + m)
  have ht0 := ht.pos
  have ht1 := ht.small
  have hr : 0 ≤ 1 - t / 4 := by linarith
  have hA := mul_le_mul_of_nonneg_right ht.warm
    (mul_nonneg (pow_nonneg hr m) (sq_nonneg ‖c - p‖))
  have hA' := mul_le_mul_of_nonneg_right
    (pow_le_one₀ hr (by linarith) (n := m)) (show 0 ≤ t / 32 * ‖c - p‖ ^ 2 by positivity)
  have hW : radius (t / 32) (c - p) (s.1 - p) ≤
      t / 32 * (1 - t / 4) ^ m * ‖c - p‖ ^ 2 := by
    have hw := h.2
    rw [pow_add] at hw
    linarith only [hw, hA]
  have hU : potential t F p c s ≤ t / 32 * ‖c - p‖ ^ 2 := by
    have hu := h.1
    rw [pow_add] at hu
    linarith only [hu, hA, hA', mul_nonneg ht0.le (sq_nonneg ‖c - p‖)]
  refine ⟨accurate_scale (v := c - p) (h := c - s.1) ?_ μ, ?_⟩
  · unfold radius at hW
    unfold Accurate
    rw [sub_sub_sub_cancel_left, norm_sub_rev p s.1]
    rw [sub_sub_sub_cancel_right] at hW
    linarith
  · have hh := recovery_geometry ht0 ht1 hU (show radius (t / 32) (c - p) (s.1 - p) ≤
        t / 32 * ‖c - p‖ ^ 2 by linarith only [hW, hA'])
    rw [sub_sub_sub_cancel_right] at hh
    have he := shifted_gap hm hμ c s.1
    change shifted f g p s.1 + μ / 2 * ‖s.1 - p‖ ^ 2 =
      (f s.1 + μ / 2 * ‖s.1 - c‖ ^ 2) - envelope f g μ c at he
    change f s.1 ≤ _
    have hhh := mul_le_mul_of_nonneg_left hh hμ.le
    dsimp [F] at hhh
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hμ.ne'] at hhh
    linarith

end LongTails.Proofs.SparseEnvelope
