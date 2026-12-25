import LongTails.Proofs.EnvelopeScale
import LongTails.Proofs.HessianModelFlowDescent
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace LongTails.Proofs.EnvelopeEscape

open LongTails.Setups.EnvelopeSaddle LongTails.Algorithms.AdaptiveSaddle EnvelopeScale
open scoped RealInnerProductSpace
open Classical

variable {p : Bounds}

lemma negative_direction {q : Public} (hd : 0 < q.δ) (g : Point q)
    (H : Point q →L[ℝ] Point q) (hs : H.toLinearMap.IsSymmetric)
    (hn : ¬∀ v, -q.δ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫) :
    downhill q g H (direction q g H) := by
  let b := hs.eigenvectorBasis rfl
  let l := hs.eigenvalues rfl
  have he (i) : H (b i) = l i • b i := hs.apply_eigenvectorBasis rfl i
  have hi : ∃ i, l i < -q.δ := by
    by_contra! h
    apply hn
    intro x
    rw [← b.sum_sq_inner_right x, Finset.mul_sum, ← b.sum_inner_mul_inner x (H x)]
    apply Finset.sum_le_sum
    intro i _
    have hh : ⟪b i, H x⟫ = ⟪H (b i), x⟫ := (hs (b i) x).symm
    rw [hh, he, real_inner_smul_left, real_inner_comm x (b i)]
    nlinarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg ⟪x, b i⟫)]
  obtain ⟨i, hi⟩ := hi
  have hev : ∃ v : Point q, ‖v‖ = 1 ∧ ⟪g, v⟫ ≤ 0 ∧ H v = l i • v := by
    rcases le_total ⟪g, b i⟫ 0 with h | h
    · exact ⟨b i, b.norm_eq_one i, h, he i⟩
    · exact ⟨-b i, by simp, by simpa using h, by rw [map_neg, he, smul_neg]⟩
  obtain ⟨v, hv, hg, heig⟩ := hev
  have hex : ∃ v, downhill q g H v := by
    refine ⟨v, hv, hg, ?_⟩
    rw [heig, norm_smul, Real.norm_eq_abs, abs_of_neg (show l i < 0 by linarith),
      inner_smul_right, real_inner_self_eq_norm_sq, hv]
    constructor <;> nlinarith
  rw [direction, dite_eq_left hex]
  exact Classical.choose_spec hex

private lemma remainder {s h κ B : ℝ} (hs : 0 < s) (hh : 0 < h) (_hg : 0 ≤ B)
    (hk : s ^ 2 ≤ κ * h)
    (hb : B ≤ s + h / (32 * s) * κ +
      2 * (s ^ 3 / h ^ 2 + s ^ 3 / h ^ 2 / s * (s + B)) * (h / (32 * s)) ^ 2) :
    2 * (s ^ 3 / h ^ 2 + s ^ 3 / h ^ 2 / s * (s + B)) * (h / (32 * s)) ^ 3 +
      h / 4096 ≤ κ * (h / (32 * s)) ^ 2 / 2 := by
  field_simp at hb ⊢
  nlinarith only [hb, hk, mul_nonneg hs.le _hg, sq_nonneg s]

lemma escape (hp : Regular p) {h : ℝ} (hh : 0 < h) (hsmall : h ≤ unitDrop p)
    {f : Point p.toPublic → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.ℓ ‖gradient f x‖)
    (y : Point p.toPublic) (hg : ‖gradient f y‖ ≤ target p.toPublic h)
    (hn : ¬stationary p.toPublic f y) :
    f (proposal p.toPublic h y (f y, gradient f y, fderiv ℝ (gradient f) y)) + h / 4096 ≤ f y := by
  let s := target p.toPublic h
  let M := s ^ 3 / h ^ 2
  let H := fderiv ℝ (gradient f) y
  let v := direction p.toPublic (gradient f y) H
  let r := h / (32 * s)
  let z := r • v
  have hs : 0 < s := target_pos hp hh
  have hr : 0 < r := by unfold r; positivity
  have hM : 0 < M := by unfold M; positivity
  have hdir : downhill p.toPublic (gradient f y) H v :=
    negative_direction hp.curv _ _ (OracleTemplate.NonlinearTemporalDiscrepancy.hessian_symmetric
      (hf.of_le (by norm_num)) y) (fun hpsd => hn ⟨hg.trans (min_le_left _ _), hpsd⟩)
  obtain ⟨hv, hgv, hneg, he⟩ := hdir
  have hz : ‖z‖ = r := by simp [z, norm_smul, hv, abs_of_pos hr]
  have hlin : ⟪gradient f y, z⟫ ≤ 0 := by
    rw [show z = r • v from rfl, inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le hgv
  have hquad : ⟪H z, z⟫ = -‖H v‖ * r ^ 2 := by
    rw [real_inner_comm, show z = r • v from rfl, map_smul, real_inner_smul_left, inner_smul_right, he]
    ring
  have hcap : M / s * ‖z‖ ^ 2 ≤ 4 := by
    rw [hz]
    unfold M r
    field_simp
    norm_num
  obtain ⟨hF, hG, hH⟩ := GradientDependentLocal.derivative_chain hf
  obtain ⟨_, hgrad, hval⟩ := GradientDependentLocal.local_models hF hG hH hM.le
    (div_pos hM hs).le (fun x => (hT x).trans (envelope hp hh hsmall (norm_nonneg _))) y z hcap
  let B := ‖gradient f (y + z)‖
  let A := M + M / s * (s + B)
  have hA : M + M / s * (‖gradient f y‖ + B) ≤ A :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) (div_pos hM hs).le)
  rw [hz] at hgrad hval
  have hb : B ≤ s + r * ‖H v‖ + 2 * A * r ^ 2 := by
    have h1 := norm_le_norm_sub_add (gradient f (y + z)) (gradient f y)
    have h2 := norm_le_norm_sub_add (gradient f (y + z) - gradient f y) (H z)
    have heq : ‖H z‖ = r * ‖H v‖ := by simp [z, norm_smul, abs_of_pos hr]
    have h3 := hgrad.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg r))
    change ‖gradient f (y + z) - gradient f y - H z‖ ≤ 2 * A * r ^ 2 at h3
    change ‖gradient f y‖ ≤ s at hg
    unfold B
    linarith
  have hk : s ^ 2 ≤ ‖H v‖ * h :=
    (target_curv hp hh).trans (mul_le_mul_of_nonneg_right hneg.le hh.le)
  have herr : 2 * A * r ^ 3 + h / 4096 ≤ ‖H v‖ * r ^ 2 / 2 :=
    remainder hs hh (norm_nonneg _) hk hb
  have h4 := (le_of_abs_le hval).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2)) (pow_pos hr 3).le)
  change f (y + z) - f y - ⟪gradient f y, z⟫ - ⟪H z, z⟫ / 2 ≤ 2 * A * r ^ 3 at h4
  simp only [proposal, hg, ite_true]
  change f (y + z) + h / 4096 ≤ f y
  linarith

end LongTails.Proofs.EnvelopeEscape
