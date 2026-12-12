import LongTails.Proofs.SeparableLogisticReferenceWork
import LongTails.Proofs.SeparableLogisticWeakPairs

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticWeakPairs
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticReferenceChain

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

structure Chain (x : ι → E) (B m loss e : ℝ) (s q : ℕ) where
  H : ℝ
  lower : m≤H
  coef : ι → ℝ
  nonneg : ∀ i,0≤coef i
  mass : ∑ i,coef i=(q:ℝ)
  energy : ‖∑ i,coef i • x i‖^2 ≤ (q:ℝ)-loss+q*e
  order : ∀ i,H*⟪∑ j,coef j • x j,x i⟫≤⟪point x B s,x i⟫

noncomputable def extend (x : ι → E) {B m loss e : ℝ} {s t T q : ℕ}
    (P : Chain x B m loss e s q) (hB : 0<B) (hm : 0<m) (he : 0≤e)
    (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,0≤⟪point x B s,x i⟫) (hst : s≤t) (htT : t≤T)
    (hpre : m≤total x B t-total x B s) (hslow : total x B t-total x B s≤P.H)
    (hwork : 2*(Fintype.card ι:ℝ)*T/B≤e*m^2) :
    Chain x B m loss e t (q+1) := by
  let M := total x B t-total x B s
  let z := fun i => coeff x B t i-coeff x B s i
  let d := point x B t-point x B s
  let v := M⁻¹ • d
  let W := ∑ j,P.coef j • x j
  have hz (i) : 0≤z i := sub_nonneg.mpr (coeff_mono x B i hst)
  have hM : 0<M := hm.trans_le hpre
  have hsum : ∑ i,z i=M := Finset.sum_sub_distrib _ _
  have hd : d=∑ i,z i • x i := by
    have h := point_interval x B s t
    change point x B s+∑ i,z i • x i=point x B t at h
    dsimp only [d]; rw [← h]; abel
  have hvec : ∑ i,(z i/M) • x i=v := by
    simp only [v,hd,Finset.smul_sum,smul_smul,div_eq_inv_mul]
  have hvec' : M • v=d := by simp [v,smul_smul,hM.ne']
  have hsum' : ∑ i,(P.coef i+z i/M) • x i=W+v := by simp only [add_smul,Finset.sum_add_distrib,hvec,W]
  have before (i : ι) : M*⟪W,x i⟫ ≤ ⟪point x B s,x i⟫ := by
    apply le_of_mul_le_mul_left (a := P.H) _ (hm.trans_le P.lower)
    calc P.H*(M*⟪W,x i⟫) = M*(P.H*⟪W,x i⟫) := mul_left_comm _ _ _
      _ ≤ M*⟪point x B s,x i⟫ := mul_le_mul_of_nonneg_left (P.order i) hM.le
      _ ≤ P.H*⟪point x B s,x i⟫ := mul_le_mul_of_nonneg_right hslow (hs i)
  let y := point x B s - M • W
  have feasible (i : ι) : 0 ≤ ⟪y,x i⟫ := by
    simpa only [y,inner_sub_left,real_inner_smul_left,sub_nonneg] using before i
  have start_eq : point x B s-y = M • W := by dsimp only [y]; abel
  have end_eq : point x B t-y = M • (W+v) := by
    rw [smul_add,hvec']; dsimp only [d,y]; abel
  refine ⟨M,hpre,fun i => P.coef i+z i/M,fun i => add_nonneg (P.nonneg i) (div_nonneg (hz i) hM.le),?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,P.mass,← Finset.sum_div,hsum,div_self hM.ne',Nat.cast_succ]
  · have work := SeparableLogisticReferenceWork.interval_from x y hB hx feasible hst htT
    rw [end_eq,start_eq,norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos hM,mul_pow,mul_pow] at work
    have overhead := hwork.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hpre 2) he)
    change M^2*‖W+v‖^2 ≤ M^2*‖W‖^2+M^2+_ at work
    have step : ‖W+v‖^2 ≤ ‖W‖^2+1+e := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hM)).mp
      nlinarith only [work,overhead]
    have previous : ‖W‖^2≤(q:ℝ)-loss+q*e := P.energy
    rw [hsum',Nat.cast_succ]; linarith only [step,previous]
  · intro i
    have update := congrArg (fun w : E => ⟪w,x i⟫) end_eq
    simp only [inner_sub_left,real_inner_smul_left] at update
    rw [hsum']; linarith only [feasible i,update]

end LongTails.Proofs.SeparableLogisticReferenceChain
