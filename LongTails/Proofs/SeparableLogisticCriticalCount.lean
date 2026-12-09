import LongTails.Proofs.SeparableLogisticStable

namespace LongTails.Proofs.SeparableLogisticCriticalCount

lemma horizon {n T : ℕ} {β u a : ℝ} (hn : 0 < (n : ℝ)) (hβ : 0 ≤ β) (hβ' : β ≤ 1/50)
    (hu : 0 ≤ u) (hu' : u ≤ 1/1000) (ha : 0 ≤ a) (hea : (T+1 : ℝ)*a ≤ u)
    (hT : 3*n*β+6*n*u+2 ≤ T) (S E : ℕ → ℝ) (neg : ℕ → Prop)
    (hS : S 0=0) (hE : E 0=0) (hup : ∀ t,S (t+1) ≤ S t+1)
    (hstrong : ∀ t ≤ T,S t+E t ≤ 5/2 → E (t+1) ≤ E t+a)
    (hneg : ∀ t ≤ T,neg t → S t ≤ 3*β/2+3*E t)
    (hpay : ∀ t ≤ T, neg t → S t+1/(2*n) ≤ S (t+1))
    (hgood : ∀ t ≤ T, S t+E t ≤ 5/2 → S (t+1)+E (t+1) ≤ 5/2 → ¬neg t → False) : False := by
  classical
  have inv (t : ℕ) (ht : t ≤ T) : E t ≤ t*a ∧ S t ≤ 1+3*β/2+3*u ∧
      (t : ℝ)/(2*n) ≤ S t := by
    induction t with
    | zero => simp [hS,hE]; positivity
    | succ t ih =>
      have ht' : t ≤ T := by omega
      obtain ⟨he,hs,hcost⟩ := ih ht'
      have ht₁ : (t : ℝ)+1 ≤ T+1 := by exact_mod_cast Nat.succ_le_succ ht'
      have he₁ : E t ≤ u := he.trans ((mul_le_mul_of_nonneg_right (by linarith : (t : ℝ) ≤ T+1) ha).trans hea)
      have hspace : S t+E t ≤ 5/2 := by linarith
      have he₂ : E (t+1) ≤ ((t : ℝ)+1)*a := by linarith [hstrong t ht' hspace]
      have he₃ : E (t+1) ≤ u := he₂.trans ((mul_le_mul_of_nonneg_right ht₁ ha).trans hea)
      have hn' : neg t := by
        by_contra h
        exact hgood t ht' hspace (by linarith [hup t]) h
      rw [Nat.cast_succ]
      refine ⟨he₂,by linarith [hneg t ht' hn',hup t],?_⟩
      rw [add_div]; linarith [hpay t ht' hn']
  obtain ⟨he,hs,hc⟩ := inv T le_rfl
  have he' : E T ≤ u := by nlinarith only [he,hea,ha]
  have hh : neg T := by
    by_contra h
    have hs' : S T+E T ≤ 5/2 := by linarith
    have hnext : E (T+1) ≤ u := by
      nlinarith only [hstrong T le_rfl hs',he,hea]
    exact hgood T le_rfl hs' (by linarith [hup T]) h
  have hneg' := hneg T le_rfl hh
  rw [div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))] at hc
  nlinarith only [hc,hT,mul_le_mul_of_nonneg_right (hneg'.trans (by linarith : 3*β/2+3*E T ≤ 3*β/2+3*u)) hn.le]

end LongTails.Proofs.SeparableLogisticCriticalCount
