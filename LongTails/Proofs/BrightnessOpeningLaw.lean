import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LongTails.Proofs.BrightnessRotationClearance

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LongTails.Proofs.BrightnessOpeningLaw

lemma pullback {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Measurable g) (hn : ∀ t, g t ≠ 0) (hi : Function.Injective f)
    {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume, P x) : ∀ᵐ t ∂volume, P (f t) := by
  obtain ⟨s, hsub, hs, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hm : Measurable f := (continuous_iff_continuousAt.mpr fun x =>
    (hd x).continuousAt).measurable
  have hpre := hs.preimage hm
  have hz : volume (f '' (f ⁻¹' s)) = 0 :=
    measure_mono_null (image_preimage_subset f s) hnull
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul hpre
    (fun x _ => (hd x).hasDerivWithinAt) hi.injOn (fun _ => 1)
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one, hz] at hj
  have hh := (setLIntegral_eq_zero_iff hpre (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg))).mp hj.symm
  filter_upwards [hh] with t ht
  by_contra hbad
  have he := ht (hsub hbad)
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hn t))).ne' he

noncomputable def opening {n : ℕ+} (d z : Fin n → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, d i * Real.sigmoid (-(d i*t+z i))

lemma ae_opening {n : ℕ+} (d z : Fin n → ℝ) (hd : ∃ i, d i ≠ 0)
    {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume, P x) : ∀ᵐ t ∂volume, P (opening d z t) := by
  let g := fun (i : Fin n) (t : ℝ) => Real.sigmoid (-(d i*t+z i))
  let slope := fun t : ℝ => (n : ℝ)⁻¹ * ∑ i, -(d i)^2 * (g i t * (1 - g i t))
  have hterm (i : Fin n) (t : ℝ) : HasDerivAt (fun s => d i * g i s)
      (-(d i)^2 * (g i t * (1 - g i t))) t := by
    have hlin := (((hasDerivAt_id t).const_mul (d i)).add_const (z i)).neg
    have h := ((Real.hasDerivAt_sigmoid _).comp t hlin).const_mul (d i)
    convert h using 1
    all_goals dsimp [g]
    ring
  have hder (t : ℝ) : HasDerivAt (opening d z) (slope t) t := by
    exact (HasDerivAt.fun_sum (fun i _ => hterm i t)).const_mul _
  have hneg (t : ℝ) : slope t < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity : 0 < (n : ℝ)⁻¹)
    have hsig (i : Fin n) : 0 < g i t * (1 - g i t) :=
      mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
    obtain ⟨i,hi⟩ := hd
    apply Finset.sum_neg'
    · intro j _
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hsig j).le
    · exact ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hi)) (hsig i)⟩
  apply pullback hder _ (fun t => (hneg t).ne) _ hP
  · dsimp [slope,g]
    fun_prop
  · exact (strictAnti_of_deriv_neg fun t => by rw [(hder t).deriv]; exact hneg t).injective

end LongTails.Proofs.BrightnessOpeningLaw
