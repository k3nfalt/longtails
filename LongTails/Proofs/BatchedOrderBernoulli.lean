import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LongTails.Proofs.BatchedOrderBernoulli

def flag (z : Bool) : ℝ := if z then 1 else 0

lemma centered_flag_norm (w : unitInterval) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun z => flag z - (w : ℝ)) q (bernoulliMeasure true false w) ≤
      ENNReal.ofReal (2 * (w : ℝ) ^ (1 / q.toReal)) := by
  let ν := bernoulliMeasure true false w
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have he : 0 ≤ 1 / q.toReal := by positivity
  have hle : 1 / q.toReal ≤ 1 := by
    rw [one_div, ← ENNReal.toReal_inv]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using ENNReal.inv_le_one.mpr hq)
  have hm : ν {true} = ENNReal.ofReal (w : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {true})]
    congr 1
    exact bernoulliMeasure_real_apply_of_mem_of_notMem w
      (measurableSet_singleton true) (by simp) (by decide)
  have hind : flag = ({true} : Set Bool).indicator (fun _ => (1 : ℝ)) := by
    funext z
    cases z <;> simp [flag]
  have hI : eLpNorm flag q ν ≤ ENNReal.ofReal ((w : ℝ) ^ (1 / q.toReal)) := by
    rw [hind]
    convert eLpNorm_indicator_const_le (μ := ν) (1 : ℝ) q (measurableSet_singleton true).nullMeasurableSet using 1
    rw [hm, ENNReal.ofReal_rpow_of_nonneg w.property.1 he]
    simp
  have hC : eLpNorm (fun _ : Bool => (w : ℝ)) q ν ≤ ENNReal.ofReal ((w : ℝ) ^ (1 / q.toReal)) := by
    rw [eLpNorm_const _ hq0 (NeZero.ne ν), measure_univ, ENNReal.one_rpow,
      mul_one, Real.enorm_eq_ofReal_abs, abs_of_nonneg w.property.1]
    exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_le_one w.property.1 w.property.2 hle)
  change eLpNorm (flag - fun _ : Bool => (w : ℝ)) q ν ≤ _
  refine (eLpNorm_sub_le hq).trans ((add_le_add hI hC).trans_eq ?_)
  have hp := Real.rpow_nonneg w.property.1 (1 / q.toReal)
  rw [← ENNReal.ofReal_add hp hp]
  congr 1
  ring

end LongTails.Proofs.BatchedOrderBernoulli
