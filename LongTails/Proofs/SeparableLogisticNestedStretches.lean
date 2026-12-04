import LongTails.Proofs.SeparableLogisticFourthCount

namespace LongTails.Proofs.SeparableLogisticNestedStretches

lemma choose (A M : ℕ → ℝ) (K : ℕ) {m : ℝ} (mp : 0<m) (zero : A 0=0) (mono : Monotone A)
    (step : ∀ i,A i+M i≤A (i+1)) (floor : ∀ i<(K+1)*(K+2),m≤M i)
    (cap : A ((K+1)*(K+2))<(3/2:ℝ)^K*m) :
    ∃ i j, 0< i ∧ i<j ∧ j<(K+1)*(K+2) ∧ m≤A i ∧ m≤A j-A i ∧
      2*(A j-A i)≤A i ∧ 2*M j≤A j-A i := by
  let w:=K+2
  let N:=(K+1)*w
  have wp : 2≤w := by dsimp only [w];omega
  have np : 0<N := by dsimp only [N];positivity
  have first : m≤A 1 := by have h:=step 0;rw [zero,zero_add] at h;exact (floor 0 np).trans h
  have start : m≤A w := first.trans (mono (by omega))
  have pick : ∃ r<K,2*(A ((r+2)*w)-A ((r+1)*w))≤A ((r+1)*w) := by
    by_contra! bad
    have grows (r : ℕ) (hr : r≤K) : (3/2:ℝ)^r*m≤A ((r+1)*w) := by
      induction r with
      | zero => simpa using start
      | succ r ih =>
        have prev:=ih (by omega)
        have gain:=bad r (by omega)
        rw [pow_succ]
        nlinarith only [prev,gain]
    exact cap.not_ge (grows K le_rfl)
  obtain ⟨r,rK,slow⟩:=pick
  let i:=(r+1)*w
  have ip : 0< i := by dsimp only [i];positivity
  have edge : i+w=(r+2)*w := by dsimp only [i];ring
  have stop : i+w≤N := by rw [edge];exact Nat.mul_le_mul_right _ (by omega)
  let B:=fun j=>A (i+j)-A i
  have bi : m≤B 1 := by dsimp only [B];linarith only [step i,floor i (by change i<N;omega)]
  have bm : Monotone B := fun a b h=>sub_le_sub_right (mono (Nat.add_le_add_left h i)) _
  have cut : ∃ t<K,2*M (i+(t+1))≤B (t+1) := by
    by_contra! bad
    have grows (t : ℕ) (ht : t≤K) : (3/2:ℝ)^t*m≤B (t+1) := by
      induction t with
      | zero => simpa using bi
      | succ t ih =>
        have prev:=ih (by omega)
        have gain:=bad t (by omega)
        have adv:=step (i+(t+1))
        dsimp only [B] at prev gain ⊢
        rw [pow_succ]
        simp only [Nat.add_assoc] at adv prev gain ⊢
        nlinarith only [prev,gain,adv]
    have final:=grows K le_rfl
    have le : i+(K+1)≤N := by dsimp only [w] at stop;omega
    have above:=mono le
    have low:=first.trans (mono ip)
    dsimp only [B] at final
    change A N<_ at cap
    linarith only [above,low,mp,cap,final]
  obtain ⟨t,tk,light⟩:=cut
  have tw : t+1<w := by dsimp only [w];omega
  have end' : i+(t+1)<N := (Nat.add_lt_add_left tw i).trans_le stop
  have sm:=mono (Nat.add_le_add_left tw.le i)
  rw [←edge] at slow
  exact ⟨i,i+(t+1),ip,by omega,end',first.trans (mono ip),bi.trans (bm (by omega)),by
    change 2*(A (i+w)-A i)≤A i at slow
    linarith only [slow,sm],light⟩

end LongTails.Proofs.SeparableLogisticNestedStretches
