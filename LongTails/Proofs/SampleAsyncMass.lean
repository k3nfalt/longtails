import LongTails.Proofs.SampleAsyncClock
import LongTails.Proofs.AbcLowerMeasure
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
noncomputable section

namespace LongTails.Proofs.SampleAsync

variable {H M : ℕ} [NeZero H]

def uniform (H : ℕ) [NeZero H] : Measure (Fin H) := (PMF.uniformOfFintype (Fin H)).toMeasure

instance : IsProbabilityMeasure (uniform H) := by unfold uniform; infer_instance

def draws (H : ℕ) [NeZero H] : Measure (ℕ → Fin H) := Measure.infinitePi fun _ => uniform H

instance : IsProbabilityMeasure (draws H) := by unfold draws; infer_instance

lemma draws_iid (H : ℕ) [NeZero H] :
    LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID
      (fun k (s : ℕ → Fin H) => s k) (uniform H) (draws H) :=
  OracleTemplate.StochasticGeneralized.infinitePi_iid (uniform H)

lemma mass (j : Fin H) : (uniform H).real {j} = (H : ℝ)⁻¹ := by
  simp [uniform, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

def tick (i : Fin M) (u : Fin H) : ℝ := if u.val = i.val then 1 else 0

def noise (i : Fin M) (u : Fin H) := (H : ℝ) * tick i u - 1

lemma tick_int (hm : M ≤ H) (i : Fin M) :
    ∫ u, tick i u ∂uniform H = (H : ℝ)⁻¹ := by
  let j : Fin H := ⟨i.val, i.isLt.trans_le hm⟩
  have he (u : Fin H) : tick i u = if u = j then 1 else 0 := by
    simp only [tick,Fin.ext_iff,j]
  rw [integral_fintype Integrable.of_finite]
  simp [he,mass]

lemma noise_mean (hm : M ≤ H) (i : Fin M) :
    ∫ u, noise i u ∂uniform H = 0 := by
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  unfold noise
  rw [integral_sub Integrable.of_finite (integrable_const _),integral_const_mul,
    tick_int hm, mul_inv_cancel₀ hh, integral_const]
  simp

lemma noise_variance (hm : M ≤ H) (i : Fin M) :
    ∫ u, noise i u ^ 2 ∂uniform H = (H : ℝ)-1 := by
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  have he (u : Fin H) : noise i u ^ 2 = ((H : ℝ)-2)*H*tick i u + 1 := by
    unfold noise tick
    split <;> ring
  simp_rw [he]
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
    tick_int hm,integral_const]
  simp only [probReal_univ,one_smul]
  rw [mul_assoc, mul_inv_cancel₀ hh]
  ring

omit [NeZero H] in
lemma tick_sq (u : Fin H) :
    ∑ i : Fin M, tick i u ^ 2 ≤ 1 := by
  by_cases hu : u.val < M
  · rw [Finset.sum_eq_single (⟨u.val,hu⟩ : Fin M)]
    · simp [tick]
    · intro j _ hj
      have h : u.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [tick,h]
    · simp
  · have he (i : Fin M) : tick i u = 0 := ite_eq_right (by omega)
    simp [he]

omit [NeZero H] in
lemma noise_sq (u : Fin H) :
    ∑ i : Fin M, noise i u ^ 2 ≤ (H : ℝ)^2 + M := by
  have h (i : Fin M) : noise i u ^ 2 ≤ (H : ℝ)^2 * tick i u ^ 2 + 1 := by
    have : 0 ≤ (H : ℝ) * tick i u := by unfold tick; split <;> positivity
    unfold noise
    nlinarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  nlinarith [mul_le_mul_of_nonneg_left (tick_sq (M := M) u) (sq_nonneg (H : ℝ))]

end LongTails.Proofs.SampleAsync
