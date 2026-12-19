import LongTails.Proofs.PooledFeedbackPackets

namespace LongTails.Proofs.PooledFeedback.Shape

variable {k d : ℕ} {S : Type} (p : Shape k) (π : Labels d k) (D : ℝ)
    (Q : S → Vec d) (U : S → Vec d → S) (s : S) (out : S → Vec d)

lemma safe_loss {b m : ℕ} (hb : b < (k+1)*m)
    (hd : ((m : ℝ)-1) * (4*p.c) ≤ D) (hs : p.safe π D Q U s out b) :
    p.c * p.a / 2 ≤
      p.obj π (out (play D (p.field π (k+1)) Q U s b).state) + p.c * p.a := by
  let W := play D (p.field π (k+1)) Q U s
  let V := p.sim π D Q U s
  have hn (t : ℕ) (ht : t ≤ b) : (W t).count < k+1 := by
    have hc := (PooledFeedback.spacing (mul_pos (by norm_num) p.hc) hd (p.bound π (k+1)) Q U s t).1
    by_contra! h
    exact (not_lt.mpr ((Nat.mul_le_mul_right m h).trans (hc.trans ht))) hb
  have recW (t : ℕ) :
      W (t+1) = send D U (W t) (p.field π (k+1) (Q (W t).state)) := by
    unfold W
    rw [play]
  have recV (q t : ℕ) :
      V q (t+1) = if (V q t).count < q then
        send D U (V q t) (p.field π ((V q t).count+1) (Q (V q t).state))
        else ⟨U (V q t).state 0,0,(V q t).count⟩ := by
    unfold V
    rw [sim]
  have couple (t : ℕ) (ht : t ≤ b) (q : ℕ) (hq : (W t).count ≤ q) :
      (V q t).state = (W t).state ∧ (V q t).count = (W t).count ∧
      ((W t).count < q → V q t = W t) := by
    induction t generalizing q with
    | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
    | succ t ih =>
      have ha : (W t).count ≤ (W (t+1)).count := by
        rw [recW]
        unfold send
        split <;> simp
      obtain ⟨hu,hv,he⟩ := ih (by omega) q (ha.trans hq)
      by_cases hh : (W t).count < q
      · let n : Fin (k+1) := ⟨(W t).count, hn t (by omega)⟩
        have ho : p.view π D Q U s out b (n, ⟨t, by omega⟩) = Q (W t).state := by
          unfold view
          dsimp only
          rw [ite_eq_left (show t < b from ht)]
          exact congrArg Q (ih (by omega) n.val le_rfl).1
        have hh' := hs (n, ⟨t, by omega⟩)
        rw [ho] at hh'
        have eq : V q (t+1) = W (t+1) := by
          rw [recV, he hh, ite_eq_left hh, recW, p.hidden_field π n _ hh']
        rw [eq]
        exact ⟨rfl,rfl,fun _ => rfl⟩
      · rw [recV, hv, ite_eq_right hh, hu]
        rw [recW] at hq ⊢
        unfold send at hq ⊢
        by_cases hf : ‖p.field π (k+1) (Q (W t).state) + (W t).debt‖ ≤ D
        · rw [ite_eq_left hf]
          exact ⟨rfl,rfl,fun h => (hh h).elim⟩
        · rw [ite_eq_right hf] at hq
          change (W t).count + 1 ≤ q at hq
          omega
  let n : Fin (k+1) := ⟨(W b).count, hn b le_rfl⟩
  have ho : p.view π D Q U s out b (n, ⟨b, by omega⟩) = out (W b).state := by
    unfold view
    dsimp only
    rw [ite_eq_right (lt_irrefl _)]
    exact congrArg out (couple b le_rfl n.val le_rfl).1
  have hh := hs (n, ⟨b, by omega⟩)
  rw [ho] at hh
  exact p.hidden_loss π _ (fun h => hh h (Fin.last k) (Nat.le_of_lt_succ n.isLt))

end LongTails.Proofs.PooledFeedback.Shape
