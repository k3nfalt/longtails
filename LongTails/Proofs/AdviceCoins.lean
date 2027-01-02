import LongTails.Proofs.AdviceExposure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open MeasureTheory
open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)

variable {b : ℕ} [NeZero b] {q : Data}

def coinLaw (b : ℕ) [NeZero b] : Measure (Fin b) := (PMF.uniformOfFintype (Fin b)).toMeasure

instance : IsProbabilityMeasure (coinLaw b) := by unfold coinLaw; infer_instance

def coins (b : ℕ) [NeZero b] : ProbabilityMeasure (Fin b) := ⟨coinLaw b, inferInstance⟩

def trials (b : ℕ) [NeZero b] := Measure.infinitePi fun _ : ℕ => coinLaw b

instance : IsProbabilityMeasure (trials b) := by unfold trials; infer_instance

def win (z : Fin b) : ℝ := if z.val = 0 then 1 else 0

lemma win_mean : ∫ z, win z ∂coinLaw b = (b : ℝ)⁻¹ := by
  have mass (j : Fin b) : (coinLaw b).real {j} = (b : ℝ)⁻¹ := by
    simp [coinLaw, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
  have hw (z : Fin b) : win z = if z = 0 then 1 else 0 := by
    simp only [win, Fin.ext_iff, Fin.val_zero]
  rw [integral_fintype Integrable.of_finite]
  simp [hw,mass]

def weight (z : Fin b) := (b : ℝ) * win z

lemma weight_mean : ∫ z, weight z ∂coinLaw b = 1 := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  unfold weight
  rw [integral_const_mul, win_mean, mul_inv_cancel₀ hb]

lemma weight_var : (∫ z, (weight z - 1)^2 ∂coinLaw b) = (b : ℝ) - 1 := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have he (z : Fin b) : (weight z - 1)^2 = ((b : ℝ) - 2)*b*win z + 1 := by
    unfold weight win
    split <;> ring
  simp_rw [he]
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
    win_mean, integral_const, probReal_univ, one_smul, mul_assoc, mul_inv_cancel₀ hb]
  ring

def thin (b : ℕ) (v : Point q → Point q) (x : Point q) (z : Fin b) :=
  weight z • v x

lemma thin_valid (f : Point q → ℝ) (v : Point q → Point q)
    (hg : ∀ x, gradient f x = v x) (hm : Measurable v)
    (hb : ∀ x, ((b : ℝ)-1) * ‖v x‖ ^ 2 ≤ q.σ ^ 2) :
    IsStochasticGradient _ _ (coinLaw b) f (thin b v) q.σ := by
  refine ⟨?_, fun _ => Integrable.of_finite, ?_, fun _ => Integrable.of_finite, ?_⟩
  · have hw : Measurable (weight (b := b)) := measurable_of_countable _
    exact (hw.comp measurable_snd).smul (hm.comp measurable_fst)
  · intro x
    unfold thin
    rw [integral_smul_const, weight_mean, one_smul, hg]
  · intro x
    have he (z : Fin b) : ‖thin b v x z - gradient f x‖ ^ 2 =
        (weight z - 1)^2 * ‖v x‖ ^ 2 := by
      rw [hg, thin, show weight z • v x - v x = (weight z - 1) • v x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [he]
    rw [integral_mul_const, weight_var]
    exact hb x

lemma win_law (t : ℕ) :
    Integrable (fun z => win (z t)) (trials b) ∧
    (∫ z, win (z t) ∂trials b) = (b : ℝ)⁻¹ := by
  have hp : MeasurePreserving (fun z : ℕ → Fin b => z t) (trials b) (coinLaw b) :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  refine ⟨hp.integrable_comp_of_integrable (show Integrable win (coinLaw b) from Integrable.of_finite), ?_⟩
  have hm : Measurable (win (b := b)) := measurable_of_countable _
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq, win_mean]

lemma hit_cost (p : Params) (t : ℕ) :
    Integrable (fun z => (hitsBefore p z t : ℝ)) (trials b) ∧
    (∫ z, (hitsBefore p z t : ℝ) ∂trials b) = (work p t : ℝ) * (b : ℝ)⁻¹ := by
  induction t with
  | zero => simp [work, hitsBefore]
  | succ t ih =>
    rw [work]
    by_cases h : usable p t
    · have he (z : ℕ → Fin b) : (hitsBefore p z (t+1) : ℝ) =
          (hitsBefore p z t : ℝ) + win (z t) := by
        simp [hitsBefore, h, win]
      simp_rw [he]
      have hw := win_law (b := b) t
      refine ⟨ih.1.add hw.1, ?_⟩
      rw [integral_add ih.1 hw.1, ih.2, hw.2]
      simp [h, add_mul]
    · simpa only [hitsBefore, h, false_and, ↓reduceIte, Nat.add_zero] using ih

lemma depth_cost (p : Params) (T : ℕ) (he : b = size p.data (clock p T).k) :
    Integrable (fun z => (level p z T : ℝ)) (trials b) ∧
    (∫ z, (level p z T : ℝ) ∂trials b) ≤ 4 * (clock p T).k := by
  have hw : (work p T : ℝ) ≤ 2 * (clock p T).k * (b : ℝ) := by
    rw [he]; exact_mod_cast work_le p T
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : (stepNo (clock p T) : ℝ) ≤ 2 * (clock p T).k := by
    exact_mod_cast (show stepNo (clock p T) ≤ 2 * (clock p T).k by
      have := (sound p T).stage
      unfold stepNo
      omega)
  have hh := hit_cost (b := b) p T
  simp only [level, Nat.cast_add]
  refine ⟨(integrable_const _).add hh.1, ?_⟩
  rw [integral_add (integrable_const _) hh.1, integral_const, probReal_univ, one_smul,
    hh.2, ← div_eq_mul_inv]
  linarith [(div_le_iff₀ hb).mpr hw]

end

end LongTails.Proofs.ScheduleAdvice
