import LongTails.Proofs.SeparableLogisticPairSchedule

open LongTails.Proofs.SeparableLogisticGramTrace
open LongTails.Proofs.SeparableLogisticPairSchedule

namespace LongTails.Proofs.SeparableLogisticPairDepth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma construct {K : (ι × Bool) → (ι × Bool) → ℝ} {s a B d D E b U : ℝ}
    (h : Kernel K s a B d D E) (J : ℕ) (l : List ι) (hnd : l.Nodup)
    (A : ℕ → ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hpow : 3/4 ≤ b^J)
    (hpair : ∀ i, ∀ x : Bool, b ≤ K (i,!x) (i,x))
    (hsize : E+(((nested J l).length : ℝ)+1)*D ≤ U) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hs : ∀ n, 0 < n → n ≤ l.length → 0 < A n ∧ d ≤ A n/4 ∧ (J : ℝ)*U ≤ A n/4)
    (hchild : ∀ n, 0 < n → n < l.length → A n ≤ a*(A (n+1)/2-E)-D)
    (v : (ι × Bool) → ℝ) (hv : Feasible v)
    (hstart : ∀ i t, l=i::t → A l.length ≤ v (i,false)) :
    ∃ w, Walk K B d D E (nested J l) v w ∧ Feasible w := by
  induction l generalizing v with
  | nil => exact ⟨v,.nil _,hv⟩
  | cons i l ih =>
    by_cases hJ : J=0
    · subst J; exact ⟨v,.nil _,hv⟩
    let sub := nested J l
    have hlen : sub.length ≤ (nested J (i::l)).length := by
      rw [nested,rounds_length]
      exact (Nat.le_succ sub.length).trans (Nat.le_mul_of_pos_left _ (by omega : 0<J))
    have hl : E+((sub.length : ℝ)+1)*D ≤ U := by
      apply le_trans _ hsize
      gcongr
      exact h.error
    obtain ⟨ha,hd,hk⟩ := hs (i::l).length (by simp) le_rfl
    apply make_rounds h i sub J (A (i::l).length) U ha hb hb' (hpair i) _ hd hpow hl hk hU hE _ hv
    · exact hstart i l rfl
    · intro x hm
      exact (List.nodup_cons.mp hnd).1 (nested_mem hm)
    · intro z hz hfirst
      apply ih (List.nodup_cons.mp hnd).2 hl (fun n hn hn' => hs _ hn (by simp; omega))
        (fun n hn hn' => hchild _ hn (by simp; omega)) z hz
      intro j t heq
      have hji : j ≠ i := by
        rintro rfl
        exact (List.nodup_cons.mp hnd).1 (by simp [heq])
      apply (hchild l.length (by simp [heq]) (by simp)).trans
      exact hfirst j hji false

lemma amplitude {a A : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hA : 0 < A) (k : ℕ) :
    let f := fun n : ℕ => A*(a/8)^(k-n)
    (∀ n ≤ k, A*(a/8)^k ≤ f n) ∧
    (∀ n < k, 8*f n=a*f (n+1)) ∧ f k=A := by
  dsimp only
  refine ⟨fun n hn => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    (by linarith : a/8 ≤ 1) (by omega)) hA.le,?_,by simp⟩
  intro n hn
  have he : k-n=k-(n+1)+1 := by omega
  rw [he,pow_succ]; ring

end LongTails.Proofs.SeparableLogisticPairDepth
