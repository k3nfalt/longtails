import LongTails.Proofs.BatchedOrderBernoulli
import LongTails.Proofs.QuantileShellOracle

open MeasureTheory
open scoped ENNReal

namespace LongTails.Proofs.BatchedOrderSparseLaws

open QuantileOracleLowerBound QuantileShellOracle

noncomputable def atoms : Fin 3 → ℝ := ![0, 1, -1]

noncomputable def marginal (w a : ℝ) (hw : 0 < w) (hw1 : w < 1) (ha : |a| ≤ w / 4) :
    ProbabilityMeasure ℝ := ⟨atomicMeasure (threeTagWeights w a) atoms,
      atomic_probability _ _ (fun i => (threeTagWeights_pos hw hw1 ha i).le) (threeTagWeights_sum _ _)⟩

noncomputable def tag (z : ℝ) : ℝ := if z = 0 then 0 else if 0 < z then 1 else -1

lemma measurable_tag : Measurable tag := by
  unfold tag
  exact measurable_const.ite (measurableSet_singleton 0)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

lemma average_tag {w a : ℝ} (hw : 0 < w) (hw1 : w < 1) (ha : |a| ≤ w / 4) :
    ∫ z, tag z ∂(marginal w a hw hw1 ha : Measure ℝ) = 2 * a := by
  change (∫ z, tag z ∂atomicMeasure (threeTagWeights w a) atoms) = _
  rw [integral_atomic _ _ (fun i => (threeTagWeights_pos hw hw1 ha i).le)]
  norm_num [Fin.sum_univ_succ, threeTagWeights, atoms, tag]
  ring

lemma mass_nonzero {w a : ℝ} (hw : 0 < w) (hw1 : w < 1) (ha : |a| ≤ w / 4) :
    (marginal w a hw hw1 ha : Measure ℝ) ({0} : Set ℝ)ᶜ = ENNReal.ofReal w := by
  change atomicMeasure (threeTagWeights w a) atoms ({0} : Set ℝ)ᶜ = ENNReal.ofReal w
  rw [atomicMeasure, Measure.finsetSum_apply, Fin.sum_univ_succ]
  simp [threeTagWeights, atoms, Measure.smul_apply, Fin.sum_univ_succ,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
  have hp := threeTagWeights_pos hw hw1 ha (1 : Fin 3)
  have hm := threeTagWeights_pos hw hw1 ha (2 : Fin 3)
  change 0 < w / 2 + a at hp
  change 0 < w / 2 - a at hm
  rw [← ENNReal.ofReal_add hp.le hm.le]
  congr 1
  ring

lemma centered_tag_norm (ν : Measure ℝ) [IsProbabilityMeasure ν] {w a : ℝ} (hw : 0 < w)
    (hw1 : w < 1) (ha : |a| ≤ w / 4) (hmass : ν ({0} : Set ℝ)ᶜ = ENNReal.ofReal w)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun z => tag z - 2 * a) q ν ≤ ENNReal.ofReal (2 * w ^ (1 / q.toReal)) := by
  let S := ({0} : Set ℝ)ᶜ
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have hz : ν S = ENNReal.ofReal w := hmass
  have he : 0 ≤ 1 / q.toReal := by positivity
  have he1 : 1 / q.toReal ≤ 1 := by
    rw [one_div, ← ENNReal.toReal_inv]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using ENNReal.inv_le_one.mpr hq)
  have htag : eLpNorm tag q ν ≤ ENNReal.ofReal (w ^ (1 / q.toReal)) := by
    have heq : (fun z => ‖tag z‖) = S.indicator (fun _ => (1 : ℝ)) := by
      funext z
      by_cases h : z = 0 <;> by_cases h' : 0 < z <;> simp [tag, S, h, h']
    rw [← eLpNorm_norm tag measurable_tag.aestronglyMeasurable, heq]
    refine (eLpNorm_indicator_const_le (1 : ℝ) q hS.nullMeasurableSet).trans_eq ?_
    rw [hz, ENNReal.ofReal_rpow_of_nonneg hw.le he]
    simp
  have hconst : eLpNorm (fun _ : ℝ => 2 * a) q ν ≤ ENNReal.ofReal (w ^ (1 / q.toReal)) := by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' (NeZero.ne ν), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal ((show 2 * |a| ≤ w by linarith).trans
      (Real.self_le_rpow_of_le_one hw.le hw1.le he1))
  change eLpNorm (tag - fun _ => 2 * a) q ν ≤ _
  apply (eLpNorm_sub_le hq).trans ((add_le_add htag hconst).trans_eq ?_)
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg hw.le _)]
  congr 1
  ring

end LongTails.Proofs.BatchedOrderSparseLaws
