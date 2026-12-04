import LongTails.Proofs.SeparableLogisticFirstFaceEnergy

open scoped RealInnerProductSpace
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory

namespace LogisticUniformFaceHotHistory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma mass {n : ℕ} (x : Fin n→E) (hx : ∀ i,‖x i‖≤1) {B θ : ℝ} (bp : 0<B)
    (tp : 0<θ) (tiny : n*θ≤1/100) {t : ℕ} (ht : 1≤t) :
    let w:=point x B t
    let S:=total x B t
    0<‖w‖ → S-‖w‖≤179/100 → S-n/2≤59/100*‖w‖ →
    1/(B*θ)≤‖w‖/100 →
    ∀ s,1≤s → s≤t → (∑ i,weight x B s i)≤9 := by
  intro w S wp loss short heat s hs st
  let c:=coeff x B t
  let r:=fun i=>‖w‖-⟪w,x i⟫
  have rp i : 0≤r i := by
    have ip:= (real_inner_le_norm w (x i)).trans ((mul_le_mul_of_nonneg_left (hx i) wp.le).trans_eq (mul_one _))
    exact sub_nonneg.mpr ip
  have cp i : 1/2≤c i := SeparableLogisticTriple.initial_weight x B t ht i
  have cov : ∑ i,c i*⟪w,x i⟫=‖w‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => rhs; rw [show w=∑ i,c i • x i from point_eq x B t]
    simp only [inner_sum,real_inner_smul_right]
  have R : ∑ i,c i*r i=(S-‖w‖)*‖w‖ := by
    simp only [r,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,cov]
    change S*‖w‖-‖w‖^2=_
    ring
  have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_right (cp i) (rp i)
  simp only [← Finset.mul_sum,R] at all
  have init:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at init
  have light i : ‖w‖*weight x B s i ≤ (5/2:ℝ)*r i+‖w‖*θ := by
    by_cases fires : θ≤weight x B s i
    · have hit:=margin_touched x bp tp s i fires
      have move:=(abs_le.mp (margin_move x B hx st i)).2
      have base:=(total_mono x B hs); rw [init] at base
      change ⟪w,x i⟫-⟪point x B s,x i⟫≤S-total x B s at move
      have far : 2/5*‖w‖≤r i := by dsimp only [r];linarith only [heat,short,hit,move,base]
      linarith only [far,mul_le_mul_of_nonneg_left (show weight x B s i≤1 from Real.sigmoid_le_one _) wp.le,
        mul_nonneg wp.le tp.le]
    · linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge fires) wp.le,rp i]
  have ub:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>light i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
  apply (mul_le_mul_iff_right₀ wp).mp
  nlinarith only [ub,all,wp,mul_le_mul_of_nonneg_right loss wp.le,mul_le_mul_of_nonneg_right tiny wp.le]

end LogisticUniformFaceHotHistory
