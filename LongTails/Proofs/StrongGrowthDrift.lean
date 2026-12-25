import LongTails.Proofs.HighProbabilityAdapted

open MeasureTheory

noncomputable section

namespace LongTails.Proofs.StrongGrowthDrift

open LongTails.Proofs.HighProbabilityAdapted

variable {Z : Type} [MeasurableSpace Z] {p : Measure Z} [IsProbabilityMeasure p]

def centered (A : Set Z) (a : ℝ) (z : Z) := a * (A.indicator (fun _ => (1 : ℝ)) z - 1 / 8)

lemma exp_linear {x : ℝ}  :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  linarith

lemma drift_mgf {A : Set Z} (hA : MeasurableSet A) {a w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hw : 1 ≤ w) (hp : p.real A ≤ Real.exp (-(2 ^ 20 * w))) :
    Integrable (fun z => Real.exp (2 ^ 18 * w * centered A a z)) p ∧
    (∫ z, Real.exp (2 ^ 18 * w * centered A a z) ∂p) ≤ Real.exp 0 := by
  let t := 2 ^ 18 * w * a
  have hw0 : 0 < w := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have htu : t ≤ 2 ^ 18 * w := mul_le_of_le_one_right (by positivity) ha'
  have he : Real.exp t * Real.exp (-(2 ^ 20 * w)) ≤ 1 / 8 := by
    rw [← Real.exp_add, show t + -(2 ^ 20 * w) = -(2 ^ 20 * w - t) by ring, Real.exp_neg,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 ^ 20 * w - t)])
  obtain ⟨hi, h⟩ := indicator_mgf hA ht hp
  have hfun : (fun z => Real.exp (2 ^ 18 * w * centered A a z)) =
      fun z => Real.exp (-(t / 8)) * Real.exp (t * A.indicator (fun _ => (1 : ℝ)) z) := by
    funext z
    rw [← Real.exp_add]
    unfold centered t
    congr 1
    ring
  rw [hfun, integral_const_mul]
  refine ⟨hi.const_mul _, (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right (exp_linear (x := t)) (Real.exp_pos (-(2 ^ 20 * w))).le
  rw [mul_assoc t] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left he ht)
  rw [neg_add_eq_sub, sub_nonpos]
  simpa [div_eq_mul_inv] using h2

lemma count_mgf {A : Set Z} (hA : MeasurableSet A) {w : ℝ} (hw : 1 ≤ w)
    (hp : p.real A ≤ Real.exp (-(2 ^ 20 * w))) :
    Integrable (fun z => Real.exp (8 * w * A.indicator (fun _ => (1 : ℝ)) z)) p ∧
    (∫ z, Real.exp (8 * w * A.indicator (fun _ => (1 : ℝ)) z) ∂p) ≤
      Real.exp (Real.exp (-(8 * w))) := by
  obtain ⟨hi, h⟩ := indicator_mgf hA (show 0 ≤ 8 * w by linarith) hp
  refine ⟨hi, h.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [sub_mul, ← Real.exp_add]
  exact (sub_le_self _ (by positivity)).trans (Real.exp_le_exp.mpr (by linarith))

end LongTails.Proofs.StrongGrowthDrift
