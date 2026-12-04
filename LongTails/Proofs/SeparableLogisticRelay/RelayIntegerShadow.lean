import LongTails.Proofs.SeparableLogisticRelay.CollisionSaturated
namespace LogisticUniformCollision.IntegerSeed
open Real Replay
lemma saturated_shadow (B m:ℝ) (bp:0≤B) (_mp:0≤m) (T:ℕ)
    (G:Fin 3→Fin 3→ℝ) (bounded:∀i j,|G i j|≤1)
    (Y X v:ℕ→Fin 3→ℝ) (eq:X 0=Y 0)
    (ideal:∀j<T,∀i,Y (j+1) i=Y j i+∑ k,v j k*G k i)
    (actual:∀j<T,∀i,X (j+1) i=X j i+∑ k,Real.sigmoid (-(B*(X j k)))*G k i)
    (signed:∀j<T,∀i,(v j i=0 ∧ 2*m≤Y j i) ∨ (v j i=1 ∧ Y j i≤ -(2*m)))
    (small:3*(T:ℝ)*Real.exp (-(B*m))≤m):
    ∀j≤T,∀i,|X j i-Y j i|≤3*(j:ℝ)*Real.exp (-(B*m)):=by
  let E:=Real.exp (-(B*m));have ep:0≤E:=(Real.exp_pos _).le
  intro j jt
  induction j with
  | zero => simp only [eq,sub_self,abs_zero,Nat.cast_zero,mul_zero,zero_mul];intro i;exact le_refl 0
  | succ j ih =>
    intro i;have jt':j<T:=lt_of_lt_of_le (Nat.lt_succ_self _) jt
    have old:=ih jt'.le
    have bound:3*(j:ℝ)*E≤m:=by
      have cast:(j:ℝ)≤T:=by exact_mod_cast jt'.le
      nlinarith only [small,mul_le_mul_of_nonneg_right cast ep]
    have coin (k:Fin 3):|Real.sigmoid (-(B*X j k))-v j k|≤E:=by
      apply binary bp
      have raw:=abs_le.mp ((old k).trans bound)
      rcases signed j jt' k with o|o
      · exact Or.inl ⟨o.1,by linarith only [raw.1,o.2]⟩
      · exact Or.inr ⟨o.1,by linarith only [raw.2,o.2]⟩
    have adv (k:Fin 3):|(Real.sigmoid (-(B*X j k))-v j k)*G k i|≤E:=by
      rw [abs_mul];simpa only [mul_one] using mul_le_mul (coin k) (bounded k i) (abs_nonneg _) ep
    have bill:|∑k:Fin 3,(Real.sigmoid (-(B*X j k))-v j k)*G k i|≤3*E:=by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      have s:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>adv k)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using s
    rw [actual j jt' i,ideal j jt' i]
    have same:X j i+∑k:Fin 3,Real.sigmoid (-(B*X j k))*G k i-(Y j i+∑k:Fin 3,v j k*G k i)
      =(X j i-Y j i)+∑k:Fin 3,(Real.sigmoid (-(B*X j k))-v j k)*G k i:=by
      simp only [sub_mul,Finset.sum_sub_distrib];ring
    rw [same];apply (abs_add_le ..).trans
    push_cast;linarith only [old i,bill]
end LogisticUniformCollision.IntegerSeed
