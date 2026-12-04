import LongTails.Proofs.SeparableLogisticGrowingWindow

namespace LongTails.Proofs.SeparableLogisticGrowingPrice

open SeparableLogisticBinomialCount LongTails.Algorithms.SeparableLogisticGrowingRate

lemma volume_bound (K r : ℕ) : volume K r≤(K+1)^r := by
  induction K generalizing r with
  | zero =>
    induction r with
    | zero => simp [volume]
    | succ r ih =>
      simp only [Nat.zero_add,one_pow] at ih ⊢
      unfold volume at ih ⊢
      rw [Finset.sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : 0<r+1),add_zero]
      exact ih
  | succ K ih =>
    cases r with
    | zero => simp [volume]
    | succ r =>
      rw [pascal]
      calc
        _≤(K+1)^(r+1)+(K+1)^r := Nat.add_le_add (ih _) (ih _)
        _=(K+2)*(K+1)^r := by ring
        _≤(K+2)*(K+2)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _=_ := by ring

lemma bound {J K r : ℕ} {A B a b : ℝ} (bn : 0≤b)
    (jA : (J:ℝ)+1≤A) (aA : 1+a≤A) (kB : (K:ℝ)+4≤B) (bB : 2*(1+b)≤B) (BA : B≤A) :
    cost J K a b r≤8*(A^(r+1)+B^(r+2)) := by
  have b1 : 1≤B := by linarith only [kB,Nat.cast_nonneg (α:=ℝ) K]
  have a1:=b1.trans BA
  have ap : 0≤A := zero_le_one.trans a1
  have bp : 0≤B := zero_le_one.trans b1
  induction r with
  | zero =>
    rw [cost]
    push_cast
    have t:=mul_le_mul kB (show b≤B by linarith only [bn,bB]) bn bp
    nlinarith only [t,aA,kB,BA,a1,one_le_pow₀ (n:=2) b1,b1]
  | succ r ih =>
    let V:ℝ:=volume J (r+1)
    have v : V≤A^(r+1) := (show V≤((J:ℝ)+1)^(r+1) by dsimp only [V];exact_mod_cast volume_bound J (r+1)).trans
      (pow_le_pow_left₀ (by positivity) jA _)
    have vp : 0≤V := by dsimp only [V];positivity
    have va:=mul_le_mul aA v vp ap
    have base:=mul_le_mul_of_nonneg_left ih (show 0≤1+b by positivity)
    have ra:=mul_le_mul_of_nonneg_right (bB.trans BA) (pow_nonneg ap (r+1))
    have rb:=mul_le_mul_of_nonneg_right bB (pow_nonneg bp (r+2))
    have one:=one_le_pow₀ (n:=r+2) a1
    have cover:=mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=r+2) b1) bp
    change 1+(1+a)*(2*V)+(1+b)*(1+cost J K a b r)≤8*(A^(r+1+1)+B^(r+2+1))
    rw [pow_succ A (r+1),pow_succ B (r+2)]
    nlinarith only [va,base,ra,rb,one_le_pow₀ (n:=r+1) a1,one,cover,bB,bn,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=r+1) a1) ap,a1]

end LongTails.Proofs.SeparableLogisticGrowingPrice
