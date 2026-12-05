import LongTails.Proofs.SeparableLogisticReferenceChain
import LongTails.Proofs.SeparableLogisticFourthPulse

namespace LongTails.Proofs.SeparableLogisticChargedChain

open SeparableLogisticTrajectory SeparableLogisticReferenceChain SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma energy {n : ℕ} (x : Fin n → E) {B m loss e δ : ℝ} {s t T q : ℕ} (P : Chain x B m loss e s q)
    (bp : 0<B) (mp : 0<m) (en : 0≤e) (hx : ∀ i,‖x i‖≤1) (fs : ∀ i,0≤⟪point x B s,x i⟫)
    (st : s≤t) (endT : t≤T) (floor : m≤total x B t-total x B s) (slow : total x B t-total x B s≤P.H)
    (ledger : 2*(n:ℝ)*T/B≤e*m^2)
    (cap : ∀ j,s≤j → j<t → mass x B j≤(1-δ)*(total x B t-total x B s)) :
    let A:=total x B t-total x B s
    let v:=A⁻¹ • (point x B t-point x B s)
    let W:=∑ i,P.coef i • x i
    ‖W+v‖^2≤(q:ℝ)+1-(loss+δ)+(q+1)*e := by
  intro A v W
  let z:=fun k=>coeff x B t k-coeff x B s k
  let d:=point x B t-point x B s
  have ap : 0<A := mp.trans_le floor
  have zn (i : Fin n) : 0≤z i := sub_nonneg.mpr (coeff_mono x B i st)
  have path := point_interval x B s t
  have vd : A • v=d := by dsimp only [v,d];rw [smul_smul,mul_inv_cancel₀ ap.ne',one_smul]
  have eq : d=∑ i,z i • x i := by dsimp only [d,z];rw [←path];abel
  have hW (i : Fin n) : A*⟪W,x i⟫≤⟪point x B s,x i⟫ := by
    rcases le_total 0 ⟪W,x i⟫ with pos|neg
    · exact (mul_le_mul_of_nonneg_right slow pos).trans (P.order i)
    exact (mul_nonpos_of_nonneg_of_nonpos ap.le neg).trans (fs i)
  have cross : A*⟪W,d⟫≤⟪point x B s,d⟫ := by
    rw [eq,inner_sum,inner_sum,Finset.mul_sum]
    simp only [real_inner_smul_right]
    exact Finset.sum_le_sum fun i _=>by nlinarith only [mul_le_mul_of_nonneg_left (hW i) (zn i)]
  have old:=SeparableLogisticFourthPulse.bounded_energy x bp hx s (t-s) (C:=(1-δ)*A)
    (fun j lo hi=>cap j lo (by omega))
  rw [show s+(t-s)=t by omega] at old
  have dist : point x B t=point x B s+d := by dsimp only [d];abel
  have norm:=norm_add_sq_real (point x B s) d
  rw [←dist] at norm
  have bill : 2*(n:ℝ)*((t-s:ℕ):ℝ)/B≤2*(n:ℝ)*T/B := by gcongr;omega
  have square : ‖d‖^2=A^2*‖v‖^2 := by rw [←vd,norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_pow]
  have scalar : ⟪W,d⟫=A*⟪W,v⟫ := by rw [←vd,real_inner_smul_right]
  have use : 2*⟪W,v⟫+‖v‖^2≤1-δ+e := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ap)).mp
    change ‖point x B t‖^2≤‖point x B s‖^2+(1-δ)*A*A+_ at old
    rw [scalar] at cross
    rw [square] at norm
    nlinarith only [norm,cross,old,bill,ledger,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mp.le floor 2) en]
  rw [norm_add_sq_real]
  have before : ‖W‖^2≤(q:ℝ)-loss+q*e := P.energy
  linarith only [before,use]

noncomputable def extend {n : ℕ} (x : Fin n → E) {B m loss e δ : ℝ} {s t T q : ℕ} (P : Chain x B m loss e s q)
    (bp : 0<B) (mp : 0<m) (en : 0≤e) (hx : ∀ i,‖x i‖≤1) (fs : ∀ i,0≤⟪point x B s,x i⟫)
    (st : s≤t) (endT : t≤T) (floor : m≤total x B t-total x B s) (slow : total x B t-total x B s≤P.H)
    (ledger : 2*(n:ℝ)*T/B≤e*m^2) (cap : ∀ j,s≤j → j<t → mass x B j≤(1-δ)*(total x B t-total x B s)) :
    Chain x B m (loss+δ) e t (q+1) := by
  let A:=total x B t-total x B s
  let z:=fun i=>coeff x B t i-coeff x B s i
  let v:=A⁻¹ • (point x B t-point x B s)
  let W:=∑ i,P.coef i • x i
  let old:=SeparableLogisticReferenceChain.extend x P bp mp en hx fs st endT floor slow (by simpa using ledger)
  refine ⟨old.H,old.lower,old.coef,old.nonneg,old.mass,?_,old.order⟩
  have path:=point_interval x B s t
  have diff : point x B t-point x B s=∑ i,z i • x i := by rw [←path];dsimp only [z];abel
  have vv : v=∑ i,(z i/A) • x i := by dsimp only [v];rw [diff,Finset.smul_sum];simp only [smul_smul,div_eq_inv_mul]
  have eq : (∑ i,old.coef i • x i)=W+v := by
    change (∑ i,(P.coef i+z i/A) • x i)=_
    rw [vv];simp only [W,add_smul,Finset.sum_add_distrib]
  rw [eq,Nat.cast_succ]
  exact energy x P bp mp en hx fs st endT floor slow ledger cap

end LongTails.Proofs.SeparableLogisticChargedChain
