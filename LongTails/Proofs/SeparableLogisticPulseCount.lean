import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPulseCount

lemma logarithmic_gain {m b x y : ℝ} (mp : 0 < m) (bp : 1 < b) (xp : 0 < x) (gain : b*x ≤ y) :
    Real.log (x/m)/Real.log b+1 ≤ Real.log (y/m)/Real.log b := by
  have h:=Real.log_le_log (mul_pos (zero_lt_one.trans bp) (div_pos xp mp))
    (show b*(x/m) ≤ y/m by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right gain mp.le)
  rw [Real.log_mul (by linarith only [bp] : b≠0) (div_pos xp mp).ne'] at h
  have pos:=Real.log_pos bp
  rw [←div_self pos.ne',←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) pos.le

lemma count (A : ℕ → ℝ) (N J : ℕ) {m b r : ℝ} (mp : 0 < m) (bp : 1 < b) (rp : 1 < r)
    (start : m ≤ A 1) (mono : Monotone A)
    (advance : ∀ (i : ℕ), 1 ≤ i → i < N →
      r*A i ≤ A (i+1) ∨ ∃ j : ℕ, j < i ∧ i+1 ≤ j+J ∧ (j=0 ∨ b*A j ≤ A (i+1))) (positive : 1 ≤ N) :
    (N:ℝ) ≤ (J:ℝ)+1+Real.log (A N/m)/Real.log r+J*(Real.log (A N/m)/Real.log b) := by
  have f (i : ℕ) (one : 1 ≤ i) : m ≤ A i := start.trans (mono one)
  have ln (i : ℕ) (one : 1 ≤ i) : 0 ≤ Real.log (A i/m) := Real.log_nonneg ((le_div_iff₀ mp).mpr (by simpa using f i one))
  have gr {i j : ℕ} (one : 1 ≤ i) (ij : i ≤ j) : Real.log (A i/m) ≤ Real.log (A j/m) :=
    Real.log_le_log (div_pos (mp.trans_le (f i one)) mp) (div_le_div_of_nonneg_right (mono ij) mp.le)
  have all (k : ℕ) (kn : k ≤ N) (one : 1 ≤ k) :
      (k:ℝ) ≤ (J:ℝ)+1+Real.log (A k/m)/Real.log r+J*(Real.log (A k/m)/Real.log b) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have bn:=Real.log_pos bp
      have rn:=Real.log_pos rp
      have non : 0 ≤ Real.log (A k/m)/Real.log r := div_nonneg (ln k one) rn.le
      have term : 0 ≤ (J:ℝ)*(Real.log (A k/m)/Real.log b) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ln k one) bn.le)
      by_cases init : k ≤ 1
      · have h : (k:ℝ) ≤ 1 := by exact_mod_cast init
        linarith only [h,non,term,Nat.cast_nonneg (α:=ℝ) J]
      obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      have ip : 1 ≤ i := by omega
      rcases advance i ip (by omega) with big|⟨j,ji,gap,first|big⟩
      · have prev:=ih i (by omega) (by omega) ip
        have step:=logarithmic_gain mp rp (mp.trans_le (f i ip)) big
        have other:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (gr ip (Nat.le_succ i)) bn.le) (Nat.cast_nonneg (α:=ℝ) J)
        rw [Nat.cast_succ]
        linarith only [prev,step,other]
      · subst j
        have limit : ((i+1:ℕ):ℝ) ≤ J := by exact_mod_cast (show i+1 ≤ J by omega)
        linarith only [limit,non,term]
      · by_cases zero : j=0
        · subst j
          have limit : ((i+1:ℕ):ℝ) ≤ J := by exact_mod_cast (show i+1 ≤ J by omega)
          linarith only [limit,non,term]
        have jp : 1 ≤ j := by omega
        have prev:=ih j (by omega) (by omega) jp
        have step:=mul_le_mul_of_nonneg_left (logarithmic_gain mp bp (mp.trans_le (f j jp)) big) (Nat.cast_nonneg (α:=ℝ) J)
        have other:=div_le_div_of_nonneg_right (gr jp (by omega : j ≤ i+1)) rn.le
        have limit : ((i+1:ℕ):ℝ) ≤ (j:ℝ)+J := by exact_mod_cast gap
        linarith only [limit,prev,step,other]
  exact all N le_rfl positive

end LongTails.Proofs.SeparableLogisticPulseCount
