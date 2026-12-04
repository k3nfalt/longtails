import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerShadow
import LongTails.Proofs.SeparableLogisticShadow
namespace LogisticUniformCollision.Adjustable
open Replay Real
lemma shifted_shadow {B d E:ℝ} (bp:0≤B) (dp:0≤d) (inside:E≤d) (T:ℕ)
    (G:Fin 3→Fin 3→ℝ) (bounded:∀i j,|G i j|≤1) (Y X v:ℕ→Fin 3→ℝ)
    (start:∀i,|X 0 i-Y 0 i|≤E)
    (ideal:∀j<T,∀i,Y (j+1) i=Y j i+∑k,v j k*G k i)
    (actual:∀j<T,∀i,X (j+1) i=X j i+∑k,Real.sigmoid (-(B*X j k))*G k i)
    (signed:∀j<T,∀i,(v j i=0 ∧ 3*d≤Y j i) ∨ (v j i=1 ∧ Y j i≤ -(3*d)))
    (small:3*(T:ℝ)*Real.exp (-(B*d))≤d):
    ∀j≤T,∀i,|X j i-Y j i|≤E+3*(j:ℝ)*Real.exp (-(B*d)):=by
  let Z:=fun j i=>Y j i+(X 0 i-Y 0 i)
  have init:X 0=Z 0:=by funext i;dsimp [Z];ring
  have work (j) (jb:j<T) (i):Z (j+1) i=Z j i+∑k,v j k*G k i:=by dsimp only [Z];rw [ideal j jb i];ring
  have signs (j) (jb:j<T) i:(v j i=0 ∧ 2*d≤Z j i) ∨ (v j i=1 ∧ Z j i≤ -(2*d)):=by
    obtain ⟨l,u⟩:=abs_le.mp ((start i).trans inside)
    dsimp only [Z];rcases signed j jb i with ⟨zero,r⟩|⟨one,r⟩
    · exact Or.inl ⟨zero,by linarith only [l,r]⟩
    · exact Or.inr ⟨one,by linarith only [u,r]⟩
  have track:=IntegerSeed.saturated_shadow B d bp dp T G bounded Z X v init work actual signs small
  intro j jb i
  rw [show X j i-Y j i=(X j i-Z j i)+(X 0 i-Y 0 i) by dsimp only [Z];ring]
  exact (abs_add_le ..).trans ((add_le_add (track j jb i) (start i)).trans_eq (add_comm ..))
lemma tap {B d E:ℝ} (bp:0≤B) (ep:0≤E) {X Y v:Fin 3→ℝ} (G:Fin 3→Fin 3→ℝ)
    (bound:∀i j,|G i j|≤1) (read:∀i,|X i-Y i|≤E)
    (weights:∀k, v k=Real.sigmoid (-(B*Y k)) ∨ (v k=0 ∧ d≤Y k) ∨ (v k=1 ∧ Y k≤ -d)):
    ∀i,|(X i+∑k,Real.sigmoid (-(B*X k))*G k i)-(Y i+∑k,v k*G k i)|≤(1+3*B)*E+3*exp (-(B*d)):=by
  intro i
  have e0:0≤exp (-(B*d)):=(exp_pos _).le
  have edge (k):|Real.sigmoid (-(B*X k))-v k|≤B*E+exp (-(B*d)):=by
    have l:|Real.sigmoid (-(B*X k))-Real.sigmoid (-(B*Y k))|≤B*E:=by
      apply (LongTails.Proofs.SeparableLogisticShadow.sigmoid_lip _ _).trans
      rw [show -(B*X k)- -(B*Y k)= -B*(X k-Y k) by ring,abs_mul,abs_neg,abs_of_nonneg bp]
      exact mul_le_mul_of_nonneg_left (read k) bp
    rcases weights k with free|frozen
    · rw [free];linarith only [l,e0]
    · apply (abs_sub_le _ _ _).trans
      exact add_le_add l (Replay.binary bp frozen)
  have bill:|∑k:Fin 3,(Real.sigmoid (-(B*X k))-v k)*G k i|≤3*(B*E+exp (-(B*d))):=by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have each k:|(Real.sigmoid (-(B*X k))-v k)*G k i|≤B*E+exp (-(B*d)):=by
      rw [abs_mul];simpa only [mul_one] using mul_le_mul (edge k) (bound k i) (abs_nonneg _) (add_nonneg (mul_nonneg bp ep) e0)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using (Finset.sum_le_sum (s:=Finset.univ) (fun k _=>each k))
  rw [show (X i+∑k,Real.sigmoid (-(B*X k))*G k i)-(Y i+∑k,v k*G k i)=X i-Y i+∑k,(Real.sigmoid (-(B*X k))-v k)*G k i by simp only [sub_mul,Finset.sum_sub_distrib];ring]
  apply (abs_add_le ..).trans
  nlinarith only [bill,read i]
end LogisticUniformCollision.Adjustable
