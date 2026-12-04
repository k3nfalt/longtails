import LongTails.Proofs.SeparableLogisticReferenceWork
import LongTails.Proofs.SeparableLogisticFourthFrame
import LongTails.Proofs.SeparableLogisticFourthContact

namespace LongTails.Proofs.SeparableLogisticFourthPulse

open SeparableLogisticTrajectory SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma bounded_energy {n : ℕ} (x : Fin n → E) {B C : ℝ} (bp : 0<B) (hx : ∀ k,‖x k‖≤1)
    (s l : ℕ) (cap : ∀ t,s≤t → t<s+l → mass x B t≤C) :
    ‖point x B (s+l)‖^2≤‖point x B s‖^2+C*(total x B (s+l)-total x B s)+2*(n:ℝ)*l/B := by
  induction l with
  | zero => simp
  | succ l ih =>
    have old:=ih (fun t lo hi=>cap t lo (by omega))
    have step:=update x 0 (point x B (s+l)) (A:=0) bp hx (by simp)
    change ‖point x B ((s+l)+1)-0‖^2≤‖point x B (s+l)-0‖^2+
      (mass x B (s+l))^2+2*(0*mass x B (s+l)+(Fintype.card (Fin n):ℝ)*Real.exp (-0))/B at step
    simp only [sub_zero,zero_mul,neg_zero,Real.exp_zero,mul_one,zero_add,Fintype.card_fin] at step
    have non : 0≤mass x B (s+l) := Finset.sum_nonneg fun i _=>Real.sigmoid_nonneg _
    have q:=mul_le_mul_of_nonneg_right (cap (s+l) (by omega) (by omega)) non
    rw [show s+(l+1)=s+l+1 by omega,total_succ,Nat.cast_succ]
    change ‖point x B (s+l+1)‖^2≤‖point x B s‖^2+C*(total x B (s+l)+mass x B (s+l)-total x B s)+_
    linear_combination old + step + q

lemma concentration {n : ℕ} (x : Fin n → E) {B m d : ℝ} (bp : 0<B) (hx : ∀ k,‖x k‖≤1)
    {s t T : ℕ} (st : s<t) (tT : t≤T) (mp : 0<m) (dp : 0<d)
    (floor : m≤total x B t-total x B s)
    (ledger : 2*(n:ℝ)*T/B≤d*m^2)
    (feas : ∀ k,0≤⟪point x B s,x k⟫)
    (radial : (1-12*d)*(total x B t-total x B s)^2≤‖point x B t-point x B s‖^2) :
    ∃ u,s≤u ∧ u<t ∧ (1-16*d)*(total x B t-total x B s)≤mass x B u := by
  by_contra! no
  let A:=total x B t-total x B s
  let C:=(1-16*d)*A
  have ap : 0<A := mp.trans_le floor
  have upper:=bounded_energy x bp hx s (t-s) (C:=C) (fun u lo hi=>(no u lo (by omega)).le)
  rw [show s+(t-s)=t by omega] at upper
  have billing : 2*(n:ℝ)*((t-s:ℕ):ℝ)/B≤2*(n:ℝ)*T/B := by gcongr;omega
  have path:=point_interval x B s t
  let v:=point x B t-point x B s
  have seq : point x B t=point x B s+v := by dsimp [v];abel
  have eq : v=∑ i,(coeff x B t i-coeff x B s i) • x i := by dsimp only [v];rw [←path];abel
  have proj : 0≤⟪point x B s,v⟫ := by
    rw [eq,inner_sum]
    exact Finset.sum_nonneg fun k _=>by rw [real_inner_smul_right];exact mul_nonneg (sub_nonneg.mpr (coeff_mono x B k st.le)) (feas k)
  have norm:=norm_add_sq_real (point x B s) v
  rw [←seq] at norm
  change (1-12*d)*A^2≤‖v‖^2 at radial
  change ‖point x B t‖^2≤‖point x B s‖^2+C*A+_ at upper
  have err:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le floor 2) dp.le
  dsimp only [C] at upper
  nlinarith only [upper,billing,ledger,err,norm,proj,radial,mul_pos dp (sq_pos_of_pos ap)]

end LongTails.Proofs.SeparableLogisticFourthPulse
