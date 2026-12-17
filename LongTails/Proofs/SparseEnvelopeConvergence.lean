import LongTails.Proofs.SparseEnvelopeInner
import LongTails.Proofs.SparseEnvelopeCost

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SparseEnvelope

open OracleTemplate RecursiveEnvelopeGeometry RecursiveEnvelopeExecution
open LongTails.Algorithms.SparseEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma base_accuracy {α t : ℝ} (ha : α ≤ 1 / 2) (hat : 128 * α ^ 2 ≤ t)
    {v h : E} (hh : ‖h - v‖ ≤ α * ‖v‖) (m : ℕ) (ht : t ≤ 1 / 2) :
    Accurate t m v h := by
  have ht0 : 0 ≤ t := by nlinarith
  have hv : ‖v‖ ≤ 2 * ‖h‖ := by
    have h1 := norm_sub_le h (h - v)
    rw [sub_sub_cancel] at h1
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg v)]
  have hp : 0 ≤ t / 32 * (1 - t / 4) ^ m * ‖v‖ ^ 2 := by
    have : 0 ≤ 1 - t / 4 := by linarith
    positivity
  unfold Accurate
  linarith only [hp, pow_le_pow_left₀ (norm_nonneg _) hh 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg α),
    mul_le_mul_of_nonneg_right hat (sq_nonneg ‖h‖)]

lemma level_guarantee {L q t α : ℝ} {B : ℕ} {f : E → ℝ} {g : E → E} {u : E}
    (hm : Model L f g) (hmin : ∀ x, f u ≤ f x)
    (ht : Tuning q t B) (ha : α ≤ 1 / 2) (hat : 128 * α ^ 2 ≤ t)
    (reply : ℕ → E → E) (he : ∀ k x, ‖reply k x - g x‖ ≤ α * ‖g x‖) (d : ℕ) :
    ∃ (F : E → ℝ) (G : E → E), Model (scale L q d) F G ∧
      (∀ x, F x - f u ≤ scale L q d / 2 * ‖x - u‖ ^ 2) ∧
      (∀ i y k, Accurate t i (G y) (evalAt reply (gradientPlan L q t B d i y) k)) ∧
      ∀ x k, f (evalAt reply (recoveryPlan L q t B d x) k) ≤ F x := by
  induction d with
  | zero =>
    refine ⟨f, g, by simpa [scale] using hm, ?_, ?_, fun _ _ => le_rfl⟩
    · intro x
      have hz : g u = 0 := by
        have hp := hm.pos
        have h := hm.upper u (u - L⁻¹ • g u)
        rw [show u - L⁻¹ • g u - u = -(L⁻¹ • g u) by abel, inner_neg_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs] at h
        have hs := (hmin _).trans h
        field_simp at hs
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g u)])
      have h := hm.upper u x
      rw [hz, inner_zero_left] at h
      simp only [scale, pow_zero, div_one]
      linarith
    · intro i y k
      exact base_accuracy ha hat (he k y) i ht.small
  | succ d ih =>
    obtain ⟨F, G, hF, hgap, hg, hr⟩ := ih
    let μ := scale L q (d + 1)
    have hq : 0 < q := by linarith [ht.ratio]
    have hL := hm.pos
    have hμ : 0 < μ := by unfold μ scale; positivity
    have hid : scale L q d = q * μ := by
      unfold μ scale
      rw [pow_succ]
      field_simp
    rw [hid] at hF
    refine ⟨envelope F G μ, envelopeField G μ, hF.envelope_model hμ, ?_, ?_, ?_⟩
    · intro x
      have hminF : F u ≤ f u := by
        simpa [sub_nonpos] using hgap u
      linarith only [hminF, hF.envelope_initial_gap hμ u x]
    · intro i y k
      have h := inner_accuracy ht hF hμ (gradientPlan L q t B d) reply hg y k i
      rw [gradientPlan]
      erw [evalAt_map]
      exact h.1
    · intro x k
      have h := inner_accuracy ht hF hμ (gradientPlan L q t B d) reply hg x k 0
      rw [recoveryPlan]
      erw [evalAt_bind]
      exact (hr _ _).trans h.2

end LongTails.Proofs.SparseEnvelope
