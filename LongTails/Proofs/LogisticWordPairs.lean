import LongTails.Proofs.LogisticWordPath

namespace LongTails.Proofs.LogisticWord
noncomputable section

variable {m d r : ℕ} {ρ A κ Y : ℝ}

def Plan (m N : ℕ) (A κ : ℝ) : Prop :=
  ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1/4 → ρ*κ = 2*m →
    ∃ (F : Frame m ρ) (b : ℝ) (i : Fin m) (C : ℝ) (J : ℕ), 0 < b ∧ b ≤ 1 ∧
      Route F b i C J ∧ C ≤ b*A^3 ∧ N ≤ J ∧ (J:ℝ) ≤ A

lemma uniform_plan (hm : 2 ≤ m) (hr : 2 ≤ r) (a : 4 ≤ A)
    (cap : (16:ℝ)^(r*(m-1)) ≤ A^2) (len : 2*((r:ℝ)+1)^(m-1) ≤ A) :
    Plan m (r^(m-1)) A κ := by
  intro ρ rp ru _
  obtain ⟨F,edge⟩ := cycle hm rp (fun _ => (1-ρ)/2) (by intro; linarith)
    (by intro _ _; ring)
  have run (k : ℕ) (i : Fin m) (hi : i.val+k < m) :
      ∃ J, Route F (1/4) i (16^(r*k)) J ∧ r^k ≤ J ∧ J+1 ≤ 2*(r+1)^k := by
    induction k generalizing i with
    | zero => simp only [mul_zero,pow_zero]; exact ⟨1,.last i,by omega⟩
    | succ k ih =>
      let j : Fin m := ⟨i.val+1,by omega⟩
      obtain ⟨J,w,lo,up⟩ := ih j (by dsimp [j]; omega)
      have e := edge i j rfl
      refine ⟨_,.extend r w rfl (by linarith) (u:=1/4) (by norm_num) (by norm_num)
        (by linarith) ?_,?_,?_⟩
      · rw [Nat.mul_succ,pow_add,mul_assoc,← mul_pow]
        norm_num
      · rw [pow_succ]; nlinarith
      · rw [pow_succ]
        nlinarith [Nat.mul_le_mul_left r up, Nat.one_le_pow k (r+1) (by omega)]
  obtain ⟨J,w,lo,up⟩ := run (m-1) ⟨0,by omega⟩ (by simp; omega)
  refine ⟨F,1/4,_,_,J,by norm_num,by norm_num,w,cap.trans ?_,lo,le_trans ?_ len⟩
  · nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg A)]
  · exact_mod_cast (show J ≤ 2*(r+1)^(m-1) by omega)

lemma alternating_plan (hd : 1 ≤ d) (hy : 100 ≤ Y) (hr : 2 ≤ r)
    (ru : (r:ℝ) ≤ Y/20) (hyκ : 4*(d:ℝ)*Y ≤ κ) (cap : Y^(10*d) ≤ A) :
    Plan (2*d) (r^d) A κ := by
  intro ρ rp _ scale
  let b := 1/Y
  have yp : 0 < Y := by linarith
  have bp : 0 < b := by unfold b; positivity
  have bu : b ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) hy
  have rb : (r:ℝ)*b ≤ 1/20 := by unfold b; field_simp; linarith
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have small : ρ ≤ b := by
    push_cast at scale
    unfold b; rw [le_div_iff₀ yp]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(d:ℝ))
    linarith only [scale,mul_le_mul_of_nonneg_left hyκ rp.le]
  let weight := fun k : ℕ => if k%2=0 then 1-ρ-b else b
  obtain ⟨F,edge⟩ := cycle (by omega : 2 ≤ 2*d) rp weight
    (by intro; unfold weight; split <;> linarith) (by
      intro k hk
      have e : ((k+1)%(2*d))%2=(k+1)%2 := Nat.mod_mod_of_dvd _ (by exact dvd_mul_right 2 d)
      unfold weight; rw [e]; split_ifs <;> first | ring1 | omega)
  let Q := 8*Y^2
  have q1 : 2 ≤ Q := by unfold Q; nlinarith
  have retain : 1/2 ≤ ((1-3*b)^2)^r := by
    rw [← pow_mul]
    refine le_trans ?_ (show 1+↑(2*r : ℕ)*(-3*b) ≤ (1-3*b)^(2*r) by
      simpa [sub_eq_add_neg,neg_mul] using one_add_mul_le_pow
        (show -2 ≤ -3*b by linarith) (2*r))
    push_cast; linarith
  have run (k : ℕ) (i : Fin (2*d)) (even : i.val%2=0) (hi : i.val+2*k+1 < 2*d) :
      ∃ J, Route F b i (Q^(k+1)) J ∧ r^(k+1) ≤ J ∧ J ≤ (4*r)^(k+1) := by
    induction k generalizing i with
    | zero =>
      let j : Fin (2*d) := ⟨i.val+1,by omega⟩
      have e := edge i j rfl
      rw [show weight i.val = 1-ρ-b by simp [weight,even]] at e
      simp only [zero_add,pow_one]
      refine ⟨_,.extend r (.last j) rfl (by linarith) (u:=1-3*b) (by linarith) (by linarith)
        (by nlinarith only [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1-b),
          small,mul_nonneg rp.le bp.le,sq_nonneg b]) ?_,by omega,by omega⟩
      nlinarith
    | succ k ih =>
      let j : Fin (2*d) := ⟨i.val+1,by omega⟩
      let l : Fin (2*d) := ⟨j.val+1,by dsimp [j]; omega⟩
      have e := edge i j rfl
      have f := edge j l rfl
      rw [show weight i.val = 1-ρ-b by simp [weight,even]] at e
      rw [show weight j.val = b by unfold weight; rw [ite_eq_right (by dsimp [j]; omega)]] at f
      obtain ⟨J,w,lo,up⟩ := ih l (by dsimp [l,j]; omega) (by dsimp [l,j]; omega)
      have weak : Route F b j (Q^(k+1+1)/2) (1+1*(1+J)) := by
        apply Route.extend 1 w rfl f (u:=b/2) (by linarith) (by linarith)
        · nlinarith [mul_le_mul_of_nonneg_left f (by linarith : 0 ≤ 1-b)]
        · rw [pow_one,pow_succ Q (k+1)]
          apply le_of_eq; unfold Q b; field_simp; norm_num
      refine ⟨_,.extend r weak rfl (by linarith) (u:=1-3*b) (by linarith) (by linarith)
        (by nlinarith only [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1-b),
          small,mul_nonneg rp.le bp.le,sq_nonneg b]) ?_,?_,?_⟩
      · linarith only [mul_le_mul_of_nonneg_left retain
          (show 0 ≤ Q^(k+1+1) by unfold Q; positivity)]
      · rw [pow_succ r (k+1)]; nlinarith
      · rw [pow_succ (4*r) (k+1)]
        have h1 : 2 ≤ (4*r)^(k+1) := le_trans (by omega : 2 ≤ 4*r)
          (Nat.le_self_pow (by omega) _)
        nlinarith [Nat.mul_le_mul_left r up]
  obtain ⟨J,w,lo,up⟩ := run (d-1) ⟨0,by omega⟩ rfl (by simp; omega)
  rw [Nat.sub_add_cancel hd] at w lo up
  have y1 : 1 ≤ Y := by linarith
  have ya := (le_self_pow₀ y1 (by omega : 10*d ≠ 0)).trans cap
  have qa : Q^d ≤ A := calc
    _ ≤ (Y^10)^d := by
      have : 0 ≤ Q := by linarith
      gcongr
      exact (show Q ≤ Y^3 by unfold Q; nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg Y)]).trans
        (pow_le_pow_right₀ y1 (by decide))
    _ ≤ _ := by rw [← pow_mul]; exact cap
  refine ⟨F,b,_,_,J,bp,by linarith,w,qa.trans ?_,lo,?_⟩
  · unfold b
    rw [one_div,inv_mul_eq_div,le_div_iff₀ yp]
    have a1 := y1.trans ya
    exact (mul_le_mul_of_nonneg_left ya (zero_le_one.trans a1)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ a1 (by decide))
  · apply le_trans _ qa
    apply le_trans (Nat.cast_le.mpr up); push_cast
    gcongr
    unfold Q; nlinarith

end
end LongTails.Proofs.LogisticWord
