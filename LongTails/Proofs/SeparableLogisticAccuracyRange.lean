import LongTails.Proofs.SeparableLogisticSparseRegime

open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticBudget
open LongTails.Proofs.SeparableLogisticSparseRegime

namespace LongTails.Proofs.SeparableLogisticAccuracyRange

lemma margin_window {c n ε : ℝ} (hc : 1 ≤ c) (hn : 1 ≤ n)
    (hjoint : 9*c*Real.log (260*c*Real.log (16*c*max n (1/ε))) ≤ Real.log n) :
    (sparseCount (4*c) n ε : ℝ) ≤ 20*c*n := by
  let L := Real.log (16*c*max n (1/ε))
  let K := ⌊L/Real.log (1+1/(256*c))⌋₊+2
  let H := ⌊8*c⌋₊+1
  have hc' : 0 < c := by linarith
  have hn' : 0 < n := by linarith
  have hL : 1 ≤ L := by
    dsimp only [L]; apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have ha : 1 ≤ max n (1/ε) := hn.trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left ha hc'.le, Real.exp_one_lt_three]
  have hden := Real.log_pos (show 1 < 1+1/(256*c) by linarith [one_div_pos.mpr (show 0<256*c by positivity)])
  have hK : (K : ℝ) ≤ 260*c*L := by
    dsimp only [K]; push_cast
    have hf := Nat.floor_le (div_nonneg (by linarith : 0 ≤ L) hden.le)
    have ha := mul_le_mul_of_nonneg_left (inverse_log hc') (show 0 ≤ L by linarith)
    have hq : L/Real.log (1+1/(256*c)) ≤ L*(1+256*c) := by rw [div_eq_mul_inv]; exact ha
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ L)]
  have hH : (H : ℝ) ≤ 9*c := by dsimp only [H]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 8*c)]
  have hK' : (0:ℝ)<K := by dsimp only [K]; positivity
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by dsimp [K]; omega)
  have hpow : (K : ℝ)^H ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos hK' _) hn',Real.log_pow]
    apply (mul_le_mul (hH) (Real.log_le_log hK' hK) (Real.log_nonneg hK₁)
      (by positivity)).trans
    exact hjoint
  rw [sparse_formula]
  change ((⌈16*n*c⌉₊+K^H+1 : ℕ) : ℝ) ≤ _
  push_cast
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*n*c)
  nlinarith [mul_le_mul_of_nonneg_right hc hn'.le]

lemma profile_budget {c n ε H : ℝ} (hc : 1 ≤ c) (hn : 1 ≤ n) (T : ℕ) :
    let L := Real.log (16*c*max n (1/ε))
    let W := 9*c*Real.log (260*c*L) ≤ Real.log n
    let M := min (if W then n else max n H) (Real.log (2/ε)/ε)
    let B := ⌈2144*c*M⌉₊
    min (sparseCount (4*c) n ε) (min T ⌈2144*c*min (max n H) (Real.log (2/ε)/ε)⌉₊) ≤
      min B (min T (sparseCount (4*c) n ε)) := by
  dsimp only
  apply le_min _ (le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _))
  by_cases hw : 9*c*Real.log (260*c*Real.log (16*c*max n (1/ε))) ≤ Real.log n
  · rw [ite_eq_left hw]
    by_cases hcut : n ≤ Real.log (2/ε)/ε
    · rw [min_eq_left hcut]
      apply (min_le_left _ _).trans
      apply (Nat.cast_le (α := ℝ)).mp
      apply (margin_window hc hn hw).trans
      exact (by nlinarith [mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ n by linarith)] :
        20*c*n ≤ 2144*c*n).trans (Nat.le_ceil _)
    · rw [min_eq_right (le_of_not_ge hcut),min_eq_right ((le_of_not_ge hcut).trans (le_max_left n H))]
      exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [ite_eq_right hw]; exact (min_le_right _ _).trans (min_le_right _ _)

lemma stopped_later {p : LongTails.Setups.SeparableLogisticLossGD.Params}
    (D : LongTails.Setups.SeparableLogisticLossGD.Data p) (η : ℝ) {j k : ℕ}
    (hj : j ≤ k) (hh : LongTails.Setups.SeparableLogisticLossGD.loss D
      ((SeparableLogisticExecution.stoppedStep D η)^[j] 0) ≤ p.ε) :
    LongTails.Setups.SeparableLogisticLossGD.loss D
      ((SeparableLogisticExecution.stoppedStep D η)^[k] 0) ≤ p.ε := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm,Function.iterate_add_apply]
  rwa [Function.iterate_fixed (by change (if _ then _ else _) = _; rw [ite_eq_left hh] :
    Function.IsFixedPt (SeparableLogisticExecution.stoppedStep D η)
      ((SeparableLogisticExecution.stoppedStep D η)^[j] 0)) r]

end LongTails.Proofs.SeparableLogisticAccuracyRange
