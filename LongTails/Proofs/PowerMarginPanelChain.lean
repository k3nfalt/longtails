import LongTails.Proofs.PowerMarginPrefix

open Real Finset

namespace LongTails.Proofs.PowerMarginPanel
open PowerMarginPrefix

variable {n : ℕ}

def balanced (T : Trial n) := ∀ i t o, 1/4 ≤ T.p i t o

lemma full {T : Trial n} (h : balanced T) (t : Tape n) : 0 < T.mass n t :=
  prod_pos fun i _ => by rw [ite_eq_left i.isLt]; exact lt_of_lt_of_le (by norm_num) (h _ _ _)

lemma charge {p q : ℝ} (hp : 1/4 ≤ p) (hq : 1/4 ≤ q) :
    p * log (p/q) ≤ p-q + 4*(p-q)^2 := by
  have h₁ : 0 < p := by linarith
  have h₂ : 0 < q := by linarith
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h₁ h₂)) h₁.le).trans ?_
  rw [show p*(p/q-1) = p-q + (p-q)^2/q by field_simp; ring]
  have hm := mul_le_mul_of_nonneg_left hq (sq_nonneg (p-q))
  exact add_le_add le_rfl ((div_le_iff₀ h₂).mpr (by linarith))

lemma chain_cell {T R : Trial n} (hT : balanced T) (hR : balanced R) (i : Fin n) :
    (∑ t, T.mass n t * log (T.p i t (t i)/R.p i t (t i))) ≤
    ∑ t, T.mass i t * (8*(T.p i t true-R.p i t true)^2) := by
  let f (t : Tape n) (o : Bool) := log (T.p i t o/R.p i t o)
  have hf : Past i f := by
    intro t u h
    unfold f
    rw [T.known i t u h,R.known i t u h]
  have he : Past (i.val+1) (fun t => f t (t i)) := by
    intro t u h
    dsimp only
    rw [hf t u (h.mono (Nat.le_succ _)),h _ (Nat.lt_succ_self _)]
  rw [T.extend i.isLt le_rfl he,T.mean i f hf]
  apply sum_le_sum
  intro t _
  refine mul_le_mul_of_nonneg_left ?_ (T.pos _ _)
  have ht := charge (hT i t true) (hR i t true)
  have hr := charge (hT i t false) (hR i t false)
  apply (add_le_add ht hr).trans
  rw [show T.p i t false = 1-T.p i t true by linarith [T.sum i t],
    show R.p i t false = 1-R.p i t true by linarith [R.sum i t]]
  exact le_of_eq (by ring)

lemma chain_total {T R : Trial n} (hT : balanced T) (hR : balanced R) :
    (∑ t, T.mass n t * log (T.mass n t / R.mass n t)) ≤
      ∑ i : Fin n, ∑ t, T.mass i t * (8*(T.p i t true-R.p i t true)^2) := by
  have h (t : Tape n) : log (T.mass n t / R.mass n t) =
      ∑ i, log (T.p i t (t i)/R.p i t (t i)) := by
    simp only [Trial.mass,Fin.isLt,ite_true]
    rw [←prod_div_distrib,log_prod]
    intro i _
    exact (div_pos (lt_of_lt_of_le (by norm_num) (hT _ _ _))
      (lt_of_lt_of_le (by norm_num) (hR _ _ _))).ne'
  simp_rw [h,mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun i _ => chain_cell hT hR i)

end LongTails.Proofs.PowerMarginPanel
