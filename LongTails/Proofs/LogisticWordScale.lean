import LongTails.Proofs.LogisticWordReplay

open Real
namespace LongTails.Proofs.LogisticWord
noncomputable section

lemma stability {A B : ℝ} {J : ℕ} (a : 64 ≤ A) (b : A^40 ≤ B) (j : (J:ℝ) ≤ A) :
    8*B*err B (1/A^8) J ≤ 1/A^8 ∧ exp (-(B*(1/A^8))) ≤ 1/A^8 := by
  have a1 : 1 ≤ A := by linarith
  have ap : 0 < A := by linarith
  have b1 := (one_le_pow₀ a1).trans b
  have bp : 0 < B := by linarith
  have rt : A^20 ≤ sqrt B := by
    apply (le_sqrt (by positivity) bp.le).mpr
    rw [← pow_mul]; exact b
  have r1 := (one_le_pow₀ a1).trans rt
  have l : log (4*B^2) ≤ 8*sqrt B := by
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      log_le_sub_one_of_pos (sqrt_pos.mpr bp), log_sqrt bp.le,r1]
  have small : 32*A^9 ≤ sqrt B := calc
    _ ≤ A*A^9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = A^10 := by ring
    _ ≤ A^20 := pow_le_pow_right₀ a1 (by decide)
    _ ≤ _ := rt
  have ex : (4*B^2)^(J+2) ≤ exp (B*(1/A^8)/2) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]; push_cast
    calc
      _ ≤ (2*A)*(8*sqrt B) := mul_le_mul_of_nonneg_left l (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ _ := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right small (sqrt_nonneg B),sq_sqrt bp.le]
  have factor : 8*B ≤ (1/A^8)*(4*B^2)^2 := by
    have h : A^8 ≤ B^3 := (pow_le_pow_right₀ a1 (by decide : 8 ≤ 40)).trans
      (b.trans (le_self_pow₀ b1 (by decide)))
    field_simp
    linarith [pow_pos bp 3]
  have pay : 8*B*err B (1/A^8) J ≤ 1/A^8 := by
    unfold err; rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    calc
      _ ≤ 1/A^8*(4*B^2)^2*(4*B^2)^J := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = 1/A^8*(4*B^2)^(J+2) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ex (by positivity)
  refine ⟨pay,le_trans ?_ pay⟩
  have one : 1 ≤ 4*B^2 := by nlinarith
  exact (exp_le_exp.mpr (by linarith [show 0 ≤ B*(1/A^8) by positivity] :
    -(B*(1/A^8)) ≤ -(B*(1/A^8)/2))).trans ((le_mul_of_one_le_left (exp_pos _).le
      (one_le_pow₀ one)).trans (le_mul_of_one_le_left (by positivity) (by linarith)))

lemma scales {m r : ℕ} {L : ℝ} (big : 1600 ≤ L) (hl : 80*(r:ℝ)*(m-1:ℕ) ≤ L) :
    let A := exp (L/50)
    2^44 ≤ A ∧ (16:ℝ)^(r*(m-1)) ≤ A^2 ∧ 2*((r:ℝ)+1)^(m-1) ≤ A := by
  intro A
  have two := log_two_lt_d9
  refine ⟨?_,?_,?_⟩
  · apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]; push_cast; linarith
  · unfold A; rw [← exp_nat_mul]
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,show (16:ℝ)=2^4 by norm_num,log_pow]
    push_cast
    linarith only [hl,big,mul_le_mul_of_nonneg_left two.le
      (show 0 ≤ (r:ℝ)*((m-1:ℕ):ℝ) by positivity)]
  · apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_pow]
    linarith only [two,big,hl,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity : 0 < (r:ℝ)+1))
      (Nat.cast_nonneg (α:=ℝ) (m-1))]

lemma scale_eq {H : ℝ} (hp : 0 < H) : H = exp (log H/50)^50 := by
  rw [← exp_nat_mul]; push_cast; rw [show 50*(log H/50)=log H by ring,exp_log hp]

end
end LongTails.Proofs.LogisticWord
