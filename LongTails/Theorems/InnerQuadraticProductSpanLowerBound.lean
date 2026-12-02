import Mathlib.Analysis.SpecialFunctions.Log.Base
import LongTails.TemplateLowerBound
import LongTails.Setups.InnerQuadraticProductSpanHardness
import LongTails.Proofs.InnerQuadraticProductSpan

namespace LongTails.Theorems.InnerQuadraticProductSpanLowerBound

open OracleTemplate LongTails.Setups.InnerQuadraticProductSpan
open LongTails.Proofs.InnerQuadraticProductSpan

noncomputable def budget :
    (let S := LongTails.Setups.InnerQuadraticProductSpanHardness.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  min (p.dimension - 2) (⌈Real.logb 2 (3 / (4 * p.accuracy))⌉₊ - 3)

theorem result :
    NonConvergence LongTails.Setups.InnerQuadraticProductSpanHardness.spec budget := by
  intro p ⟨hp, hd, hε⟩ A ha b hb
  have hN := hb 0
  change b 0 ≤ min (p.dimension - 2) (⌈Real.logb 2 (3 / (4 * p.accuracy))⌉₊ - 3) at hN
  have hdim : b 0 + 2 ≤ p.dimension :=
    (Nat.le_sub_iff_add_le hd).mp (hN.trans (min_le_left _ _))
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hx : 0 < 3 / (4 * p.accuracy) := by
    have := hp.2.1
    positivity
  have hx2 : 2 < Real.logb 2 (3 / (4 * p.accuracy)) := by
    apply (Real.lt_logb_iff_rpow_lt hbase hx).mpr
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
    apply (lt_div_iff₀ (by linarith [hp.2.1])).mpr
    norm_num
    linarith
  have hr := hN.trans (min_le_right _ _)
  have hceil : (b 0 + 2 : ℕ) < ⌈Real.logb 2 (3 / (4 * p.accuracy))⌉₊ := by
    have ht : 2 < ⌈Real.logb 2 (3 / (4 * p.accuracy))⌉₊ :=
      Nat.lt_ceil.mpr (by exact_mod_cast hx2)
    omega
  have hpw := (Real.lt_logb_iff_rpow_lt hbase hx).mp (Nat.lt_ceil.mp hceil)
  rw [Real.rpow_natCast] at hpw
  have hgap : p.accuracy < (3 / 4 : ℝ) / 2 ^ (b 0 + 2) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have h := (lt_div_iff₀ (show 0 < 4 * p.accuracy by linarith [hp.2.1])).mp hpw
    linarith
  have heq : b = fun _ ↦ b 0 := funext fun i ↦ congrArg b (Subsingleton.elim i 0)
  rw [heq]
  exact ⟨hardInstance p.dimension, hardOracle p.dimension, hard_admissible p,
    small_budget_failure p hp (b 0) hdim hgap A ha⟩

end LongTails.Theorems.InnerQuadraticProductSpanLowerBound
