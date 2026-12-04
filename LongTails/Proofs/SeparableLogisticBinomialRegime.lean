import LongTails.Proofs.SeparableLogisticBinomialCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open LongTails.Proofs.SeparableLogisticBinomialCount

namespace LongTails.Theorems.SeparableLogisticLossGD

def binom {d : ℕ} (k : ℕ) (i : Fin d) : ℕ := k.choose i

end LongTails.Theorems.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticBinomialRegime

lemma formula (K d : ℕ) :
    (∑ i : Fin (d+1),LongTails.Theorems.SeparableLogisticLossGD.binom K i)=volume K d :=
  Fin.sum_univ_eq_sum_range (fun i => K.choose i) (d+1)

lemma weighted (k d : ℕ) {a : ℝ} (ha : 1≤a) : (volume k d:ℝ)≤a^d*(1+1/a)^k := by
  have hp : 0<a := by linarith
  have hbase : 1≤1+1/a := by linarith only [one_div_pos.mpr hp]
  induction k generalizing d with
  | zero =>
    have hz (j : ℕ) : volume 0 j=1 := by
      induction j with
      | zero => simp [volume]
      | succ j ih =>
        unfold volume at ih ⊢
        rw [Finset.sum_range_succ,ih]; simp
    rw [hz,pow_zero,mul_one,Nat.cast_one]
    exact one_le_pow₀ ha
  | succ k ih =>
    cases d with
    | zero => simpa [volume] using one_le_pow₀ (n:=k+1) hbase
    | succ d =>
      rw [pascal,Nat.cast_add]
      apply (add_le_add (ih (d+1)) (ih d)).trans
      rw [pow_succ (1+1/a),pow_succ a]
      exact le_of_eq (by field_simp)

lemma polynomial {K d : ℕ} {n : ℝ}
    (hK : (K:ℝ)≤8*Real.log n) (hd : (d:ℝ)≤Real.log n/16) :
    (volume K d:ℝ)≤Real.exp (3*Real.log n/4) := by
  have ha := weighted K d (a:=16) (by norm_num)
  have hl : 0≤Real.log n := by linarith only [hd,show 0≤(d:ℝ) by positivity]
  have hsmall := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1:ℝ)+1/16)
  have hbig : Real.log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]
  have h₁ := mul_le_mul hd hbig (Real.log_nonneg (by norm_num)) (by linarith only [hl])
  have h₂ := mul_le_mul hK hsmall (Real.log_nonneg (by norm_num)) (by linarith only [hl])
  apply ha.trans
  calc
    (16:ℝ)^d*(1+1/16)^K = Real.exp ((d:ℝ)*Real.log 16+(K:ℝ)*Real.log (1+1/16)) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [h₁,h₂])

end LongTails.Proofs.SeparableLogisticBinomialRegime
