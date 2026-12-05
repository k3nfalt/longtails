import LongTails.Proofs.SeparableLogisticLevelWindow

namespace LongTails.Proofs.SeparableLogisticLevelPrice

open SeparableLogisticBinomialCount LongTails.Algorithms.SeparableLogisticLevelRate

lemma volume_choose (J s : ℕ) : volume J s≤(J+s).choose s := by
  induction J generalizing s with
  | zero =>
    induction s with
    | zero => simp [volume]
    | succ s ih =>
      simp only [Nat.zero_add,Nat.choose_self] at ih ⊢
      unfold volume at ih ⊢
      rw [Finset.sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : 0<s+1),add_zero]
      exact ih
  | succ J ih =>
    cases s with
    | zero => simp [volume]
    | succ s =>
      rw [pascal]
      have a:=ih (s+1)
      have b:=ih s
      have mono : (J+s).choose s≤(J+s+1).choose s := Nat.choose_le_choose s (by omega)
      have p : (J+1+(s+1)).choose (s+1)=(J+s+1).choose s+(J+(s+1)).choose (s+1) := by
        rw [show J+1+(s+1)=(J+s+1)+1 by omega,Nat.choose_succ_succ,show J+s+1=J+(s+1) by omega]
      omega

lemma hockey (M r n : ℕ) :
    (∑ j∈Finset.range n,(M+j+1).choose r)+(M+1).choose (r+1)=(M+n+1).choose (r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : (M+(n+1)+1).choose (r+1)=(M+n+1).choose r+(M+n+1).choose (r+1) :=
      Nat.choose_succ_succ (M+n+1) r
    rw [Finset.sum_range_succ,p]
    omega

lemma bound {J K : ℕ} {a b : ℝ} (an : 0≤a) (bn : 0≤b) (r n : ℕ) :
    1+cost J K a b r n≤2*(1+a)*((J+n+r+1).choose r:ℝ)+
      ((K+4:ℕ)*(1+b)+2+a)*((n+r).choose r:ℝ) := by
  induction r generalizing n with
  | zero =>
    rw [cost]
    simp only [Nat.choose_zero_right,Nat.cast_one,mul_one]
    nlinarith only [an,bn,Nat.cast_nonneg (α:=ℝ) (K+4)]
  | succ r ih =>
    rw [cost]
    let c0:ℝ:=(K+4:ℕ)*(1+b)+2+a
    have c1 : 1≤c0 := by
      dsimp only [c0];nlinarith only [an,bn,Nat.cast_nonneg (α:=ℝ) (K+4)]
    have terms:=Finset.sum_le_sum fun j (_ : j∈Finset.range n)=>ih (j+1)
    have split : (∑ j∈Finset.range n,(2*(1+a)*((J+(j+1)+r+1).choose r:ℝ)+
        ((K+4:ℕ)*(1+b)+2+a)*((j+1+r).choose r:ℝ)))=
        2*(1+a)*(∑ j∈Finset.range n,((J+(j+1)+r+1).choose r:ℝ))+
        c0*(∑ j∈Finset.range n,((j+1+r).choose r:ℝ)) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    rw [split] at terms
    have v : (∑ i∈Finset.range (r+2),J.choose i)≤(J+(r+1)).choose (r+1) := volume_choose J (r+1)
    have h1:=hockey (J+r+1) r n
    have h2:=hockey r r n
    have vm : (J+(r+1)).choose (r+1)≤(J+r+1+1).choose (r+1) := Nat.choose_le_choose _ (by omega)
    have s1 : ((∑ i∈Finset.range (r+2),J.choose i:ℕ):ℝ)+∑ j∈Finset.range n,((J+(j+1)+r+1).choose r:ℝ)
        ≤((J+n+(r+1)+1).choose (r+1):ℝ) := by
      have e : ∀ j,J+(j+1)+r+1=J+r+1+j+1 := fun j=>by omega
      simp only [e]
      have : (∑ i∈Finset.range (r+2),J.choose i)+∑ j∈Finset.range n,(J+r+1+j+1).choose r
          ≤(J+n+(r+1)+1).choose (r+1) := by
        rw [show J+n+(r+1)+1=J+r+1+n+1 by omega];omega
      exact_mod_cast this
    have s2 : (1:ℝ)+∑ j∈Finset.range n,((j+1+r).choose r:ℝ)≤((n+(r+1)).choose (r+1):ℝ) := by
      have e : ∀ j,j+1+r=r+j+1 := fun j=>by omega
      simp only [e]
      have one : (r+1).choose (r+1)=1 := Nat.choose_self _
      have : 1+∑ j∈Finset.range n,(r+j+1).choose r≤(n+(r+1)).choose (r+1) := by
        rw [show n+(r+1)=r+n+1 by omega];omega
      exact_mod_cast this
    push_cast at s1
    change 1+((1+a)*(2*((∑ i∈Finset.range (r+2),J.choose i:ℕ):ℝ))+
      ∑ j∈Finset.range n,(1+cost J K a b r (j+1)))≤
      2*(1+a)*((J+n+(r+1)+1).choose (r+1):ℝ)+c0*((n+(r+1)).choose (r+1):ℝ)
    push_cast
    have p1:=mul_le_mul_of_nonneg_left s1 (show 0≤2*(1+a) by positivity)
    have p2:=mul_le_mul_of_nonneg_left s2 (show 0≤c0 by linarith only [c1])
    nlinarith only [terms,p1,p2,c1]

end LongTails.Proofs.SeparableLogisticLevelPrice
