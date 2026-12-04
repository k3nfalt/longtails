import LongTails.Proofs.SeparableLogisticNestedSelection

namespace LongTails.Proofs.SeparableLogisticBinomialSelection

open LongTails.Proofs.SeparableLogisticNestedSelection

def span : ℕ → ℕ → ℕ
  | 0, K => K+2
  | r+1, K => 1+∑ i ∈ Finset.range K, span r (i+1)

lemma span_pos (r K : ℕ) : 0 < span r K := by
  cases r with
  | zero => simp [span]
  | succ r => simp [span]

lemma span_le (r K : ℕ) : span r K ≤ 2*(K+r+1).choose (r+1) := by
  induction r generalizing K with
  | zero => simp [span]; omega
  | succ r ih =>
    have hsum : ∀ K : ℕ, 1+∑ i ∈ Finset.range K, span r (i+1) ≤ 2*(K+(r+1)+1).choose (r+1+1) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_range_succ]
        have h1 := ih (K+1)
        have hp : (K+1+(r+1)+1).choose (r+1+1) =
            (K+1+r+1).choose (r+1)+(K+(r+1)+1).choose (r+1+1) := by
          rw [show K+1+(r+1)+1 = (K+1+r+1)+1 by omega,Nat.choose_succ_succ,
            show K+1+r+1 = K+(r+1)+1 by omega]
        omega
    exact hsum K

lemma select (A M : ℕ → ℝ) (r : ℕ) {m : ℝ} (mono : Monotone A)
    (step : ∀ i,A i+M i ≤ A (i+1)) : ∀ (K s : ℕ),
    (∀ i : ℕ, s ≤ i → i < s+span r K → m ≤ M i) →
    A (s+span r K)-A s < (3/2:ℝ)^K*m → ∃ t < s+span r K, Stretches A M m r s t := by
  induction r with
  | zero =>
    intro K s floor cap
    have box : span 0 K = K+2 := rfl
    rw [box] at floor cap ⊢
    have first := step s
    have base := floor s le_rfl (by omega)
    have one : m ≤ A (s+1)-A s := by linarith only [base,first]
    have found : ∃ j < K, 2*M (s+j+1) ≤ A (s+j+1)-A s := by
      by_contra! no
      have growth (j : ℕ) (hj : j ≤ K) : (3/2:ℝ)^j*m ≤ A (s+j+1)-A s := by
        induction j with
        | zero => simpa using one
        | succ j ih =>
          have pos := no j (by omega)
          have bill := step (s+j+1)
          have old := ih (by omega)
          rw [pow_succ]
          simp only [Nat.add_assoc] at pos bill old ⊢
          nlinarith only [pos,bill,old]
      have final := growth K le_rfl
      have cover := mono (show s+K+1 ≤ s+(K+2) by omega)
      linarith only [final,cap,cover]
    obtain ⟨j,jK,cut⟩ := found
    refine ⟨s+j+1,by omega,.last (by omega) ?_ cut⟩
    have hi := mono (show s+1 ≤ s+j+1 by omega)
    linarith only [one,hi]
  | succ r ih =>
    intro K s floor cap
    let z := fun j : ℕ => s+1+∑ i ∈ Finset.range j, span r (i+1)
    have zs (j : ℕ) : z (j+1) = z j+span r (j+1) := by
      dsimp only [z]; rw [Finset.sum_range_succ]; omega
    have top : z K = s+span (r+1) K := by dsimp only [z,span]; omega
    have z0 : z 0 = s+1 := by simp [z]
    have ord : Monotone z := monotone_nat_of_le_succ fun j => by rw [zs]; omega
    have rad : 0 < span (r+1) K := span_pos _ _
    have base := floor s le_rfl (by omega)
    have start : m ≤ A (z 0)-A s := by rw [z0]; linarith only [step s,base]
    have cut : ∃ j < K, 2*(A (z (j+1))-A (z j)) ≤ A (z j)-A s ∧
        A (z (j+1))-A (z j) < (3/2:ℝ)^(j+1)*m := by
      by_contra! no
      have grow (j : ℕ) (hj : j ≤ K) : (3/2:ℝ)^j*m ≤ A (z j)-A s := by
        induction j with
        | zero => simpa using start
        | succ j ihj =>
          have old := ihj (by omega)
          have hpre : 0 ≤ A (z j)-A s := by
            have := mono (show s ≤ z j by dsimp only [z]; omega)
            linarith only [this]
          by_cases hc : 2*(A (z (j+1))-A (z j)) ≤ A (z j)-A s
          · have big := no j (by omega) hc
            linarith only [big,hpre]
          · rw [pow_succ]; nlinarith only [hc,old]
      have final := grow K le_rfl
      rw [top] at final; linarith only [cap,final]
    obtain ⟨j,jK,cut,small⟩ := cut
    have right : z (j+1) ≤ s+span (r+1) K := (ord jK).trans_eq top
    have left : s+1 ≤ z j := by dsimp only [z]; omega
    obtain ⟨t,ht,path⟩ := ih (j+1) (z j) (fun i lo hi => floor i (by omega)
      (by rw [← zs] at hi; omega)) (by rw [← zs]; exact small)
    rw [← zs] at ht
    refine ⟨t,by omega,.next (by omega) ?_ ?_ path⟩
    · have := mono (show z 0 ≤ z j from ord (Nat.zero_le j))
      linarith only [start,this]
    · linarith only [cut,mono ht.le]

end LongTails.Proofs.SeparableLogisticBinomialSelection
