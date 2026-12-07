import LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace LogisticDualCover
noncomputable section
variable {E ι:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype ι]
lemma score (x:ι→E)(B:ℝ)(i:ι)(s v:ℕ):
    ⟪point x B v,x i⟫=⟪point x B s,x i⟫+∑j,(coeff x B v j-coeff x B s j)*⟪x j,x i⟫:=by
  conv_lhs => lhs;rw [←point_interval x B s v]
  simp only [inner_add_left,sum_inner,real_inner_smul_left]
end
end LogisticDualCover
end

section
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace CreditDyadicCut
noncomputable section
variable {E I J:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Fintype J]

lemma group (x:I→E)(B:ℝ)(a:I→ℝ)(pos:∀i,0≤a i){t v:ℕ}(tv:t≤v){τ K:ℝ}
    (cost:∀j,∑i,a i*max 0 ⟪x j,x i⟫≤K)
    (hit:∀i,0<a i→∃k,t≤k ∧ k≤v ∧ ⟪point x B k,x i⟫≤τ) :
    (∑i,a i*⟪point x B v,x i⟫)≤τ*(∑i,a i)+K*(total x B v-total x B t):=by
  have h(i):a i*⟪point x B v,x i⟫≤τ*a i+∑j,(a i*max 0 ⟪x j,x i⟫)*(coeff x B v j-coeff x B t j):=by
    rcases (pos i).lt_or_eq with pp|zz
    · obtain ⟨k,tk,kv,sc⟩:=hit i pp
      have one(j):(coeff x B v j-coeff x B k j)*⟪x j,x i⟫≤
          max 0 ⟪x j,x i⟫*(coeff x B v j-coeff x B t j):=by
        rw [mul_comm]
        exact mul_le_mul (le_max_right ..) (sub_le_sub_left (coeff_mono x B j tk) _)
          (sub_nonneg.mpr (coeff_mono x B j kv)) (le_max_left ..)
      have s:=add_le_add sc (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j))
      rw [←LogisticDualCover.score] at s
      have z:=mul_le_mul_of_nonneg_left s (pos i)
      simpa only [mul_add,Finset.mul_sum,mul_assoc,mul_comm τ] using z
    · simp [←zz]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm] at z
  apply z.trans
  apply add_le_add_right
  change _≤K*((∑j,coeff x B v j)-(∑j,coeff x B t j))
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (cost j) (sub_nonneg.mpr (coeff_mono x B j tv))

lemma missing (x:I→E)(B:ℝ)(a:J→I→ℝ)(loss:I→ℝ)(pos:∀z i,0≤a z i)
    (sep:∀j,1≤loss j+∑z,∑i,a z i*⟪x j,x i⟫)
    {s e:ℕ}(se:s≤e)(cut:J→ℕ)(time:∀z,cut z≤e){τ:ℝ}(cap:J→ℝ)
    (cost:∀z j,∑i,a z i*max 0 ⟪x j,x i⟫≤cap z)
    (warm:(τ*(∑z,∑i,a z i)+(∑j,loss j*(coeff x B e j-coeff x B s j))+
      (∑z,cap z*(total x B e-total x B (cut z))))<
       total x B e-total x B s + ∑z,∑i,a z i*⟪point x B s,x i⟫) :
    ∃z i,0<a z i ∧ ∀k,cut z≤k→k≤e→τ<⟪point x B k,x i⟫:=by
  classical
  by_contra! no
  have groupCosts(z):=group x B (a z) (pos z) (time z) (τ:=τ) (cost z) (by
    intro i ai
    obtain ⟨k,ck,ke,h⟩:=no z i ai
    exact ⟨k,ck,ke,h⟩)
  have top:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>groupCosts z)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at top
  let d:=fun j=>coeff x B e j-coeff x B s j
  have eq:total x B e-total x B s=∑j,d j:=(Finset.sum_sub_distrib ..).symm
  have lower:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_right (sep j) (sub_nonneg.mpr (coeff_mono x B j se)))
  simp only [one_mul,add_mul,Finset.sum_add_distrib] at lower
  have swap:(∑j,(∑z,∑i,a z i*⟪x j,x i⟫)*d j)=∑z,∑i,a z i*(⟪point x B e,x i⟫-⟪point x B s,x i⟫):=by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [LogisticDualCover.score x B i s e,add_sub_cancel_left,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [d];ring
  change (∑j,d j)≤(∑j,loss j*d j)+_ at lower
  rw [swap] at lower
  simp only [mul_sub,Finset.sum_sub_distrib] at lower
  change τ*_+(∑j,loss j*d j)+_< _ at warm
  linarith only [warm,top,lower,eq]
end
end CreditDyadicCut
end

section
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace CreditDyadicCut
noncomputable section

lemma cross (M:ℕ→ℝ){s e:ℕ}{d:ℝ}(dp:0<d)(du:d<1)(mp:0<M e-M s)(se:s≤e):
    ∃t,s≤t ∧ t<e ∧ M t-M s≤(1-d)*(M e-M s) ∧ M e-M (t+1)≤d*(M e-M s):=by
  classical
  have ex:∃k,s≤k ∧ M e-M k≤d*(M e-M s):=⟨e,se,by nlinarith only [mul_pos dp mp]⟩
  let k:=Nat.find ex
  have ph:s≤k ∧ M e-M k≤d*(M e-M s):=Nat.find_spec ex
  have ord:s<k:=lt_of_le_of_ne ph.1 (fun eq=>by
    have h:=ph.2;rw [←eq] at h;nlinarith only [h,mul_pos (sub_pos.mpr du) mp])
  have ke:k≤e:=Nat.find_min' ex (show s≤e ∧ M e-M e≤d*(M e-M s) from ⟨se,by nlinarith only [mul_pos dp mp]⟩)
  have sk:s≤k-1:=by omega
  have no:¬(s≤k-1 ∧ M e-M (k-1)≤d*(M e-M s)):=Nat.find_min ex (show k-1<k by omega)
  have nlt:d*(M e-M s)<M e-M (k-1):=lt_of_not_ge (fun h=>no ⟨sk,h⟩)
  refine ⟨k-1,sk,by omega,by nlinarith only [nlt],?_⟩
  rw [show k-1+1=k by omega];exact ph.2

variable {E I J:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I] [Fintype J]

def clean (x:I→E)(B τ:ℝ)(T:ℕ)(F:Finset I)(s e:ℕ):Prop:=
  e≤T ∧ ∀j∉F,∀t,s≤t→t<e→τ<⟪point x B t,x j⟫

end
end CreditDyadicCut
end

end LongTails.Proofs.SeparableLogisticObtuseRates
