import LongTails.Proofs.SeparableLogisticSGDExecution
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDSampling

open LongTails.Setups.SeparableLogisticLossSGD
open LongTails.Proofs.SeparableLogisticSGDSlowDrift

lemma measurable_iterate {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (η : ℝ)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s))
    (t : ℕ) : Measurable fun ω => iterate η z (fun s => J s ω) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hz : Measurable fun ω => z (J t ω) := (measurable_from_top (f := z)).comp (hJ t)
    simp only [iterate]
    have hc : Measurable fun ω =>
        η * Real.sigmoid (-⟪iterate η z (fun s => J s ω) t, z (J t ω)⟫) :=
      measurable_const.mul ((show Continuous Real.sigmoid by fun_prop).measurable.comp (Measurable.inner ih hz).neg)
    exact ih.add (hc.smul hz)

lemma norm_iterate_le {d : ℕ} {ι : Type*} (η R : ℝ) (hη : 0 ≤ η)
    (z : ι → EuclideanSpace ℝ (Fin d)) (hz : ∀ k, ‖z k‖ ≤ R) (idx : ℕ → ι) (t : ℕ) :
    ‖iterate η z idx t‖ ≤ η * R * t := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    simp only [iterate]
    have hs := Real.sigmoid_pos (-⟪iterate η z idx t, z (idx t)⟫)
    have hs1 := Real.sigmoid_le_one (-⟪iterate η z idx t, z (idx t)⟫)
    calc ‖iterate η z idx t + (η * Real.sigmoid (-⟪iterate η z idx t, z (idx t)⟫)) • z (idx t)‖
        ≤ ‖iterate η z idx t‖ + η * Real.sigmoid (-⟪iterate η z idx t, z (idx t)⟫) * ‖z (idx t)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ η * R * t + η * 1 * R := by
          have hzR := hz (idx t)
          have hR : 0 ≤ R := (norm_nonneg _).trans hzR
          gcongr
      _ = η * R * (t + 1 : ℕ) := by push_cast; ring

lemma log_one_add_exp_neg_le (m : ℝ) : Real.log (1 + Real.exp (-m)) ≤ Real.log 2 + |m| := by
  have hpos : 0 < 1 + Real.exp (-m) := by positivity
  have h : 1 + Real.exp (-m) ≤ 2 * Real.exp |m| := by
    have h1 : 1 ≤ Real.exp |m| := Real.one_le_exp (abs_nonneg m)
    have h2 : Real.exp (-m) ≤ Real.exp |m| := Real.exp_le_exp.2 (neg_le_abs m)
    linarith
  calc Real.log (1 + Real.exp (-m)) ≤ Real.log (2 * Real.exp |m|) := Real.log_le_log hpos h
    _ = Real.log 2 + |m| := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

lemma loss_nonneg' {p : Params} (D : Data p) (w : Point p) : 0 ≤ loss D w := by
  unfold loss
  refine div_nonneg (Finset.sum_nonneg fun i _ => Real.log_nonneg ?_) (by positivity)
  linarith [Real.exp_pos (-⟪w, signed D i⟫)]

lemma loss_le_of_norm {p : Params} (D : Data p) (w : Point p) {R : ℝ}
    (hR : ∀ i, ‖signed D i‖ ≤ R) : loss D w ≤ Real.log 2 + ‖w‖ * R := by
  unfold loss
  have hn : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  rw [div_le_iff₀ hn]
  calc ∑ i, Real.log (1 + Real.exp (-⟪w, signed D i⟫))
      ≤ ∑ _i : Fin p.n, (Real.log 2 + ‖w‖ * R) := by
        refine Finset.sum_le_sum fun i _ => (log_one_add_exp_neg_le _).trans ?_
        have := abs_real_inner_le_norm w (signed D i)
        have hw := norm_nonneg w
        nlinarith [hR i]
    _ = (Real.log 2 + ‖w‖ * R) * p.n := by simp [mul_comm]; ring

lemma integrable_loss_iterate {p : Params} (D : Data p) {R η : ℝ} (hη : 0 ≤ η)
    (hR : ∀ i, ‖signed D i‖ ≤ R) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℕ → Ω → Fin p.n) (hJ : ∀ s, Measurable (J s)) (T : ℕ) :
    Integrable (fun ω => loss D (iterate η (signed D) (fun s => J s ω) T)) P := by
  have hmeas : Measurable fun ω => loss D (iterate η (signed D) (fun s => J s ω) T) := by
    have hit := measurable_iterate η (signed D) J hJ T
    have hcont : Continuous (loss D) := by
      unfold loss
      refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
      exact Continuous.log (by fun_prop) fun w => by positivity
    exact hcont.measurable.comp hit
  refine Integrable.of_bound (C := Real.log 2 + η * R * T * R) hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg' _ _)]
  refine (loss_le_of_norm _ _ hR).trans ?_
  have := norm_iterate_le η R hη (signed D) hR (fun s => J s ω) T
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR ⟨0, p.n.pos⟩)
  nlinarith

end LongTails.Proofs.SeparableLogisticSGDSampling
