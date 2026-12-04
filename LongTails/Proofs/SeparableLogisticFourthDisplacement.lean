import LongTails.Proofs.SeparableLogisticFourthRigidity

namespace LongTails.Proofs.SeparableLogisticFourthDisplacement

open SeparableLogisticTrajectory SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma bounded {n : ℕ} (x : Fin n → E) {B : ℝ} (bp : 0<B) (hx : ∀ a,‖x a‖≤1)
    {s t : ℕ} (st : s≤t) (fs : ∀ a,0≤⟪point x B s,x a⟫) {C : ℝ}
    (cap : ∀ v,s≤v → v<t → mass x B v≤C) :
    ‖point x B t-point x B s‖^2≤C*(total x B t-total x B s)+2*(n:ℝ)*(t-s:ℕ)/B := by
  induction t,st using Nat.le_induction with
  | base => simp
  | succ t st ih =>
    have last:=ih (fun v lo hi=>cap v lo (by omega))
    have step:=update x (point x B s) (point x B t) (A:=0) bp hx fs
    simp only [zero_mul,neg_zero,Real.exp_zero,mul_one,zero_add,Fintype.card_fin] at step
    change ‖point x B (t+1)-point x B s‖^2≤‖point x B t-point x B s‖^2+(mass x B t)^2+2*(n:ℝ)/B at step
    have mn : 0≤mass x B t := Finset.sum_nonneg fun i _=>Real.sigmoid_nonneg _
    have fee:=mul_le_mul_of_nonneg_right (cap t st (by omega)) mn
    rw [total_succ,show t+1-s=(t-s)+1 by omega,Nat.cast_add,Nat.cast_one]
    change _≤C*(total x B t+mass x B t-total x B s)+_
    linear_combination last + step + fee

lemma mass_cap {n : ℕ} (x : Fin n → E) (B : ℝ) (v : ℕ) (G : Finset (Fin n)) (size : G.card≤3)
    {θ : ℝ} (tn : 0≤θ) (cold : ∀ a,a∉G → weight x B v a≤θ) : mass x B v≤3+n*θ := by
  classical
  have term a : weight x B v a≤(if a∈G then (1:ℝ) else 0)+θ := by
    split_ifs with mem
    · exact (Real.sigmoid_le_one _).trans (by linarith only [tn])
    · simpa using cold a mem
  have bill:=Finset.sum_le_sum (s:=Finset.univ) fun a _=>term a
  simp [Finset.sum_add_distrib] at bill
  change (∑ a,weight x B v a)≤_
  exact bill.trans (by exact_mod_cast (show (G.card:ℝ)+n*θ≤3+n*θ by gcongr;exact_mod_cast size))

lemma short {n : ℕ} (x : Fin n → E) {B θ m : ℝ} (bp : 0<B) (tn : 0≤θ) (small : (n:ℝ)*θ≤1/4)
    (hx : ∀ a,‖x a‖≤1) {s t T : ℕ} (st : s≤t) (tT : t≤T) (fs : ∀ a,0≤⟪point x B s,x a⟫)
    (mp : 0<m) (thermal : 2*(n:ℝ)*T/B≤m/4) (G : Finset (Fin n)) (size : G.card≤3)
    (cold : ∀ v,s≤v → v<t → ∀ a,a∉G → weight x B v a≤θ) :
    let A:=total x B t-total x B s
    m≤A → (99/100)*A^2≤‖point x B t-point x B s‖^2 → A≤4 := by
  intro A amount radial
  have energy:=bounded x bp hx st fs (fun v sv vt=>mass_cap x B v G size tn (cold v sv vt))
  change _≤(3+n*θ)*A+_ at energy
  have step : (2*(n:ℝ)*(t-s:ℕ))/B≤2*(n:ℝ)*T/B := by gcongr;omega
  by_contra! no
  have stiff:=mul_lt_mul_of_pos_right no (mp.trans_le amount)
  nlinarith only [energy,step,thermal,amount,radial,stiff,mul_le_mul_of_nonneg_right small (mp.trans_le amount).le,mp]

end LongTails.Proofs.SeparableLogisticFourthDisplacement
