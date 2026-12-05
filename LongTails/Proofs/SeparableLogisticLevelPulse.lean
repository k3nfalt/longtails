import LongTails.Proofs.SeparableLogisticPulseSplit

namespace LongTails.Proofs.SeparableLogisticLevelPulse

open SeparableLogisticBinomialCount

lemma count (A : ℕ → ℝ) (N : ℕ) {d m U : ℝ} (g : ℕ → ℝ) (gn : ∀ j,0≤g j) (dp : 0<d)
    (du : d≤1/128) (mp : 0<m) (up : 0≤U) (start : m≤A 1) (zero : A 0=0) (mono : Monotone A)
    (spread : ∀ k j, j<k → k≤N → 2*A k≤3*A (j+1) →
      (∀ i, i≤j → A (i+1)-A i≤(1-16*d)*A (j+1)) → (k:ℝ)≤j+U)
    (pulse : ∀ k i n, i<k → k≤N → A k≤2*A (i+1) → A k<m*(1/(16*d))^(n+1) →
      (k:ℝ)≤ i+1+g (n+1)) :
    ∀ k, k≤N → 1≤k → ∀ n : ℕ, A k<m*(1/(16*d))^(n+1) →
      (k:ℝ)≤U*(1+Real.log (A k/m)/Real.log (3/2))+∑ j∈Finset.range (n+1),(1+g (j+1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro kn k1 n lev
  have l32 : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have above (i : ℕ) (hi : 1≤ i) : m≤A i := start.trans (mono hi)
  have lg (i : ℕ) (hi : 1≤ i) : 0≤Real.log (A i/m) :=
    Real.log_nonneg ((le_div_iff₀ mp).mpr (by linarith only [above i hi]))
  have Qn (n : ℕ) : 0≤∑ j∈Finset.range n,(1+g (j+1)) :=
    Finset.sum_nonneg fun j _=>by linarith only [gn (j+1)]
  have pos : 0<A k := mp.trans_le (above k k1)
  have ratio : 0≤Real.log (A k/m)/Real.log (3/2) := div_nonneg (lg k k1) l32.le
  obtain ⟨j,jk,small,big⟩:=crossing A 0 k (by linarith only [pos] : 0<2*A k/3)
    (by simp only [Nat.zero_add,zero,sub_zero];linarith only [pos])
  simp only [Nat.zero_add,zero,sub_zero] at small big
  by_cases flat : ∀ i, i≤j → A (i+1)-A i≤(1-16*d)*A (j+1)
  · have s:=spread k j jk kn (by linarith only [big]) flat
    by_cases j0 : j=0
    · rw [j0,Nat.cast_zero,zero_add] at s
      nlinarith only [s,Qn (n+1),mul_nonneg up ratio]
    · have j1 : 1≤j := by omega
      have hj:=ih j jk (by omega) j1 n ((mono jk.le).trans_lt lev)
      have aj:=mp.trans_le (above j j1)
      have step : Real.log (A j/m)+Real.log (3/2)≤Real.log (A k/m) := by
        rw [←Real.log_mul (div_pos aj mp).ne' (by norm_num)]
        apply Real.log_le_log (by positivity)
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right mp]
        linarith only [small]
      have q : Real.log (A j/m)/Real.log (3/2)≤Real.log (A k/m)/Real.log (3/2)-1 := by
        rw [div_le_iff₀ l32,sub_mul,div_mul_cancel₀ _ l32.ne']
        linarith only [step]
      nlinarith only [s,hj,mul_le_mul_of_nonneg_left q up]
  · push Not at flat
    obtain ⟨i,ij,giant⟩:=flat
    have ik:=ij.trans_lt jk
    have jp : 0≤A (j+1) := (by rw [zero] : 0≤A 0).trans (mono (Nat.zero_le _))
    have ip : 0≤A i := (by rw [zero] : 0≤A 0).trans (mono (Nat.zero_le _))
    have jK:=mono (show j+1≤k by omega)
    have iJ:=mono (show i+1≤j+1 by omega)
    have room : A k≤2*A (i+1) := by
      nlinarith only [mul_le_mul_of_nonneg_right du jp,giant,big,ip,jp]
    have low : A i≤16*d*A k := by
      nlinarith only [giant,iJ,mul_le_mul_of_nonneg_left jK dp.le]
    have pl:=pulse k i n ik kn room lev
    rw [Finset.sum_range_succ]
    by_cases i0 : i=0
    · rw [i0,Nat.cast_zero,zero_add] at pl
      nlinarith only [pl,Qn n,mul_nonneg up ratio,up]
    · have i1 : 1≤ i := by omega
      have ai:=above i i1
      have den : 0<16*d := by positivity
      cases n with
      | zero =>
        exfalso
        have e : 16*d*(m*(1/(16*d))^(0+1))=m := by rw [zero_add,pow_one];field_simp
        nlinarith only [low,ai,e,mul_lt_mul_of_pos_left lev den]
      | succ n =>
        have e : 16*d*(m*(1/(16*d))^(n+1+1))=m*(1/(16*d))^(n+1) := by
          rw [pow_succ _ (n+1)];field_simp
        have li : A i<m*(1/(16*d))^(n+1) := by
          nlinarith only [low,e,mul_lt_mul_of_pos_left lev den]
        have hi:=ih i ik (by omega) i1 n li
        have ml:=Real.log_le_log (div_pos (mp.trans_le ai) mp)
          (div_le_div_of_nonneg_right (mono ik.le) mp.le)
        have q:=div_le_div_of_nonneg_right ml l32.le
        nlinarith only [pl,hi,mul_le_mul_of_nonneg_left q up]

end LongTails.Proofs.SeparableLogisticLevelPulse
