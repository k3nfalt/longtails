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
  have hH := hm.trans_le P.lower
  have hsum : ∑ i,z i=M := Finset.sum_sub_distrib _ _
  have hd : d=∑ i,z i • x i := by
    have h := point_interval x B s t
    change point x B s+∑ i,z i • x i=point x B t at h
    dsimp only [d]; rw [← h]; abel
  have hvec : ∑ i,(z i/M) • x i=v := by
    simp only [v,hd,Finset.smul_sum,smul_smul,div_eq_inv_mul]
  have hvec' : M • v=d := by simp [v,smul_smul,hM.ne']
  have hsum' : ∑ i,(P.coef i+z i/M) • x i=W+v := by simp only [add_smul,Finset.sum_add_distrib,hvec,W]
  have hvn : ‖v‖≤1 := by
    rw [show ‖v‖=‖d‖/M by simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos hM,div_eq_inv_mul],div_le_one hM]
    exact norm_diff_le x B hx hst
  refine ⟨M,hpre,fun i => P.coef i+z i/M,fun i => add_nonneg (P.nonneg i) (div_nonneg (hz i) hM.le),?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,P.mass,← Finset.sum_div,hsum,div_self hM.ne',Nat.cast_succ]
  · rw [hsum',norm_add_sq_real,Nat.cast_succ]
    have hcross : P.H*⟪W,d⟫≤⟪point x B s,d⟫ := by
      rw [hd,inner_sum,inner_sum,Finset.mul_sum]
      simp only [real_inner_smul_right]
      apply Finset.sum_le_sum; intro i _
      linarith only [mul_le_mul_of_nonneg_left (P.order i) (hz i)]
    have hE := SeparableLogisticReferenceWork.interval x hB hx hst htT
    change 2*⟪point x B s,d⟫+‖d‖^2≤M^2+_ at hE
    rw [← hvec',real_inner_smul_right,hvec'] at hcross
    have hnorm : ‖d‖^2=M^2*‖v‖^2 := by rw [← hvec',norm_smul,Real.norm_eq_abs,abs_of_pos hM,mul_pow]
    rw [hnorm] at hE
    have hz' : 0≤P.H*M-M^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hslow) hM.le]
    have hprod : m^2≤P.H*M := by simpa only [← sq] using mul_le_mul P.lower hpre hm.le hH.le
    have hv : 2*⟪W,v⟫+‖v‖^2 ≤ 1+e := by
      apply (mul_le_mul_iff_right₀ (mul_pos hH hM)).mp
      nlinarith only [hcross,hE,hwork,mul_le_mul_of_nonneg_left hprod he,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvn 2) hz']
    have hW : ‖W‖^2≤(q:ℝ)-loss+q*e := P.energy
    linarith only [hW,hv]
  · intro i
    rw [hsum',inner_add_left,mul_add]
    have before : M*⟪W,x i⟫ ≤ ⟪point x B s,x i⟫ := by
      by_cases hi : 0≤⟪W,x i⟫
      · exact (mul_le_mul_of_nonneg_right hslow hi).trans (P.order i)
      · exact (mul_nonpos_of_nonneg_of_nonpos hM.le (le_of_not_ge hi)).trans (hs i)
    have hdiff : M*⟪v,x i⟫=⟪point x B t,x i⟫-⟪point x B s,x i⟫ := by
      rw [← real_inner_smul_left,hvec',show d=point x B t-point x B s from rfl,inner_sub_left]
    linarith only [before,hdiff]

end LongTails.Proofs.SeparableLogisticReferenceChain
