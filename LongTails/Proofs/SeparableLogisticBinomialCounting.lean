import LongTails.Proofs.SeparableLogisticCounting

namespace LongTails.Proofs.SeparableLogisticBinomialCounting

open LongTails.Proofs.SeparableLogisticCounting

def wid (r K : ℕ) : ℕ := 2*(K+r).choose r-1

lemma wid_zero (K : ℕ) : wid 0 K = 1 := by simp [wid]

lemma wid_succ (r K : ℕ) : wid (r+1) K+1+wid r (K+1) = wid (r+1) (K+1) := by
  unfold wid
  have h1 : 0 < (K+(r+1)).choose (r+1) := Nat.choose_pos (by omega)
  have h2 : 0 < (K+1+r).choose r := Nat.choose_pos (by omega)
  have hp : (K+1+(r+1)).choose (r+1) = (K+1+r).choose r+(K+(r+1)).choose (r+1) := by
    rw [show K+1+(r+1) = (K+1+r)+1 by omega,Nat.choose_succ_succ,
      show K+1+r = K+(r+1) by omega]
  omega

lemma wid_mono (r K : ℕ) : wid r (K+1) ≤ wid (r+1) (K+1) := by
  have := wid_succ r K
  omega

variable {ι : Type*} [DecidableEq ι]

lemma binomial_count (touch : ℕ → Finset ι) (S : ℕ → ℝ) (N : ℕ) (G : Finset ι) {ρ m : ℝ}
    (hρ : 0 < ρ) (hm : 0 < m) (hS : ∀ j < N, S j+m ≤ S (j+1))
    (hone : ∀ (A : Finset ι) (s : ℕ), A.card = 1 → s+2 ≤ N → ¬ confined touch A s 2)
    (hfull : ∀ (A : Finset ι) (a q e : ℕ), A ⊆ G → 2 ≤ A.card → a ≤ q → q < e → e ≤ N →
      confined touch A a (e-a) → (∀ i ∈ A, ∃ j, q ≤ j ∧ j < e ∧ i ∈ touch j) →
      S q-S a ≤ ρ*(S e-S a))
    (r : ℕ) : ∀ (K : ℕ) (A : Finset ι) (a l : ℕ), A.card = r+1 → A ⊆ G → a+l ≤ N →
      confined touch A a l → S (a+l)-S a < (1/ρ)^K*m → l ≤ wid r K := by
  have smono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : S i ≤ S j := by
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · have := ih (by omega) (by omega)
        linarith [hS j (by omega)]
  induction r with
  | zero =>
    intro K A a l hA _ hN hc _
    rw [wid_zero]
    by_contra! h
    exact hone A a hA (by omega) (fun t ht => hc t (by omega))
  | succ r ih =>
    intro K
    induction K with
    | zero =>
      intro A a l _ _ hN _ hgrow
      have hl : l = 0 := by
        by_contra h
        have h1 := hS a (by omega)
        have h2 := smono (a+1) (a+l) (by omega) hN
        simp only [pow_zero,one_mul] at hgrow
        linarith
      rw [hl]; exact Nat.zero_le _
    | succ K ihK =>
      intro A a l hA hG hN hc hgrow
      have hsub (i : ι) (hi : i ∈ A) (b d : ℕ) (hb : a ≤ b) (hd : b+d ≤ a+l)
          (hskip : ∀ j, b ≤ j → j < b+d → i ∉ touch j) : d ≤ wid r (K+1) := by
        apply ih (K+1) (A.erase i) b d (by rw [Finset.card_erase_of_mem hi,hA]; omega)
          ((Finset.erase_subset _ _).trans hG) (by omega)
        · intro t ht x hx
          apply Finset.mem_erase.mpr
          refine ⟨fun e => hskip (b+t) (by omega) (by omega) (e ▸ hx),?_⟩
          have := hc (b+t-a) (by omega)
          rw [show a+(b+t-a) = b+t by omega] at this
          exact this hx
        · have h1 := smono a b hb (by omega)
          have h2 := smono (b+d) (a+l) hd hN
          linarith
      by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ l ∧ ∀ i ∈ A, ∃ j, a+l-d ≤ j ∧ j < a+l ∧ i ∈ touch j
      · classical
        let d := Nat.find hex
        obtain ⟨hd1,hdl,hfl⟩ : 1 ≤ d ∧ d ≤ l ∧ ∀ i ∈ A, ∃ j, a+l-d ≤ j ∧ j < a+l ∧ i ∈ touch j :=
          Nat.find_spec hex
        have hcost := hfull A a (a+l-d) (a+l) hG (by omega) (by omega) (by omega) hN
          (by rw [show a+l-a = l by omega]; exact hc) hfl
        have hpre : l-d ≤ wid (r+1) K := by
          apply ihK A a (l-d) hA hG (by omega) (fun t ht => hc t (by omega))
          rw [show a+(l-d) = a+l-d by omega]
          have hpow : ρ*((1/ρ)^(K+1)*m) = (1/ρ)^K*m := by
            rw [pow_succ]; field_simp
          have := mul_lt_mul_of_pos_left hgrow hρ
          linarith
        have hsuf : d-1 ≤ wid r (K+1) := by
          by_cases h0 : d-1 = 0
          · rw [h0]; exact Nat.zero_le _
          · have hmin := Nat.find_min hex (show d-1 < d by omega)
            have hnot : ¬ ∀ i ∈ A, ∃ j, a+l-(d-1) ≤ j ∧ j < a+l ∧ i ∈ touch j :=
              fun hh => hmin ⟨by omega,by omega,hh⟩
            push Not at hnot
            obtain ⟨i,hi,hskip⟩ := hnot
            exact hsub i hi (a+l-(d-1)) (d-1) (by omega) (by omega)
              (fun j h1 h2 => hskip j h1 (by omega))
        have := wid_succ r K
        omega
      · by_cases h0 : l = 0
        · rw [h0]; exact Nat.zero_le _
        · have hnot : ¬ ∀ i ∈ A, ∃ j, a+l-l ≤ j ∧ j < a+l ∧ i ∈ touch j :=
            fun hh => hex ⟨l,by omega,le_rfl,hh⟩
          push Not at hnot
          obtain ⟨i,hi,hskip⟩ := hnot
          exact (hsub i hi a l le_rfl le_rfl
            (fun j h1 h2 => hskip j (by omega) h2)).trans (wid_mono r K)

end LongTails.Proofs.SeparableLogisticBinomialCounting
