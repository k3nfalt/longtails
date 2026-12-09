import Mathlib.Tactic
namespace LogisticUniformRelay
lemma expand_count {P:ℕ→ℝ→Prop} {u ρ a:ℝ} (n:ℕ) (grow:0≤a) (rp:0≤ρ) (up:0≤u)
    (init:P 0 u) (mono:∀k q r,q≤r→P k q→P k r)
    (move:∀k<n,∀A,0≤A→P k A→P (k+1) (Real.exp a*A+ρ)):
    P n ((u+n*ρ)*Real.exp ((n:ℝ)*a)):=by
  have h (i:ℕ) (le:i≤n):P i ((u+i*ρ)*Real.exp ((i:ℝ)*a)):=by
    induction i with
    | zero=>simpa using init
    | succ j ih=>
      have jn:j<n:=by omega
      have h:=move j jn _ (by positivity) (ih jn.le)
      apply mono (j+1) _ _ _ h
      have ex:Real.exp (((j+1:ℕ):ℝ)*a)=Real.exp ((j:ℝ)*a)*Real.exp a:=by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
      have en:=Real.one_le_exp_iff.mpr (mul_nonneg (by positivity : 0≤((j+1:ℕ):ℝ)) grow)
      have ee:=mul_le_mul_of_nonneg_left en rp
      rw [ex] at ee ⊢;rw [Nat.cast_succ]
      nlinarith only [ee]
  exact h n le_rfl
lemma expand_epochs {P:ℕ→ℝ→Prop} {u ρ x:ℝ} (T:ℕ) (w:ℕ→ℝ) (size:0≤x) (rp:0≤ρ) (up:0≤u)
    (pos:∀j<T,0≤w j) (init:P 0 (u*Real.exp x)) (mono:∀j q r,q≤r→P j q→P j r)
    (step:∀j<T,∀A,0≤A→P j A→P (j+1) ((A+ρ)*Real.exp (w j))):
    P T ((u+T*ρ)*Real.exp (x+∑j∈Finset.range T,w j)):=by
  have go (k:ℕ) (hk:k≤T):P k ((u+k*ρ)*Real.exp (x+∑j∈Finset.range k,w j)):=by
    induction k with
    | zero=>simpa using init
    | succ k ih=>
      have kt:k<T:=by omega
      have H:=step k kt _ (by positivity) (ih kt.le)
      apply mono (k+1) _ _ _ H
      let E:=Real.exp (x+∑j∈Finset.range k,w j)
      have en:1≤E:=Real.one_le_exp_iff.mpr (add_nonneg size (Finset.sum_nonneg (fun j hj=>pos j (by have t:=Finset.mem_range.mp hj;omega))))
      have δ:=mul_le_mul_of_nonneg_left en rp
      rw [Finset.sum_range_succ,←add_assoc (a:=x),Real.exp_add (x+∑j∈Finset.range k,w j) (w k),Nat.cast_succ]
      rw [←mul_assoc (u+(↑k+1)*ρ)]
      apply (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le)
      change (u+↑k*ρ)*E+ρ≤(u+(↑k+1)*ρ)*E
      nlinarith only [δ]
  exact go T le_rfl
end LogisticUniformRelay
