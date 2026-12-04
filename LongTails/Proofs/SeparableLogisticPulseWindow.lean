import LongTails.Proofs.SeparableLogisticPulseCount

namespace LongTails.Proofs.SeparableLogisticPulseWindow

lemma tail (A M : ℕ → ℝ) {m d U : ℝ} (K N : ℕ) (_mp : 0 < m) (dp : 0 < d)
    (mono : Monotone A) (jump : ∀ i < N, A i+M i ≤ A (i+1)) (floor : ∀ i < N, m ≤ M i)
    (cap : A N ≤ U) (count : U < (1+1/(128*d))^K*m)
    (price : ∀ j t,1 ≤ j → j < t → t < N → A t-A j ≤ A j → 4*M t ≤ A t → A t-A j ≤ 128*d*M t)
    {h i : ℕ} (hi : h < i) (bound : i < N) (pos : 0 ≤ A (h+1))
    (short : 4*(A i-A (h+1)) ≤ A (h+1)) : i+1 ≤ h+(K+4) := by
  by_contra! large
  let j:=h+1
  have fit : j+1+K ≤ i := by dsimp only [j];omega
  have pos' : 0 ≤ A j := pos
  have up : A i-A j ≤ A j := by change 4*(A i-A j) ≤ A j at short;linarith only [short,pos']
  have lower (l : ℕ) (lk : l ≤ K) : (1+1/(128*d))^l*m ≤ A (j+1+l)-A j := by
    induction l with
    | zero =>
      simp only [Nat.add_zero,pow_zero,one_mul]
      linarith only [jump j (by omega),floor j (by omega)]
    | succ l ih =>
      let t:=j+1+l
      have ti : t+1 ≤ i := by dsimp only [t];omega
      have jt : j < t := by dsimp only [t];omega
      have mid:=mono ti
      have old:=mono jt.le
      have move:=jump t (by omega)
      have small : 4*M t ≤ A t := by
        change 4*(A i-A j) ≤ A j at short
        linarith only [mid,old,move,short]
      have data:=price j t (by dsimp only [j];omega) jt (by omega) (by linarith only [up,mono (by omega : t ≤ i)]) small
      have adv : (A t-A j)/(128*d) ≤ M t := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [data])
      have growth : (1+1/(128*d))*(A t-A j) ≤ A (t+1)-A j := by
        rw [add_mul,one_mul,one_div,mul_comm _ (A t-A j),←div_eq_mul_inv]
        linarith only [move,adv]
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans growth
  have last:=lower K le_rfl
  have limit:=mono (fit.trans bound.le)
  linarith only [last,limit,cap,pos',count]

lemma length (A M : ℕ → ℝ) {m d U : ℝ} (K N : ℕ) (one : 1 ≤ N) (mp : 0 < m)
    (dp : 0 < d) (small : d ≤ 1/128) (zero : A 0=0) (mono : Monotone A)
    (jump : ∀ i < N, A i+M i ≤ A (i+1)) (floor : ∀ i < N, m ≤ M i)
    (cap : A N ≤ U) (count : U < (1+1/(128*d))^K*m)
    (giant : ∀ i,1 ≤ i → i < N → 2*M i ≤ A i →
      ∃ h < i,(1-16*d)*A i ≤ A (h+1)-A h)
    (price : ∀ j t,1 ≤ j → j < t → t < N → A t-A j ≤ A j → 4*M t ≤ A t → A t-A j ≤ 128*d*M t) :
    (N:ℝ) ≤ (K+4:ℕ)+1+Real.log (A N/m)/Real.log (3/2)+
      (K+4:ℕ)*(Real.log (A N/m)/Real.log (1/(16*d))) := by
  have non (i : ℕ) : 0 ≤ A i := zero ▸ mono (Nat.zero_le i)
  have st : m ≤ A 1 := by
    have z:=jump 0 (by omega)
    rw [zero,zero_add] at z
    exact (floor 0 (by omega)).trans z
  apply SeparableLogisticPulseCount.count A N (K+4) mp ((one_lt_div (by positivity)).mpr (by linarith only [small])) (by norm_num : (1:ℝ)<3/2) st mono _ one
  intro i oi iN
  by_cases heavy : A i < 2*M i
  · exact Or.inl (by linarith only [heavy,jump i iN])
  obtain ⟨h,hi,mass⟩:=giant i oi iN (le_of_not_gt heavy)
  have inc:=mono (show h+1 ≤ i by omega)
  have weak:=mul_le_mul_of_nonneg_right small (non i)
  have short : 4*(A i-A (h+1)) ≤ A (h+1) := by nlinarith only [mass,weak,non h,non i]
  have gap:=tail A M K N mp dp mono jump floor cap count price hi iN (non _) short
  refine Or.inr ⟨h,hi,gap,Or.inr ?_⟩
  have order:=mono (Nat.le_succ i)
  rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith only [mass,inc,mul_le_mul_of_nonneg_left order dp.le]

end LongTails.Proofs.SeparableLogisticPulseWindow
