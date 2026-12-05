import LongTails.Proofs.SeparableLogisticReferenceWork
import LongTails.Proofs.SeparableLogisticFirstFaceSeparator

namespace LongTails.Proofs.SeparableLogisticFourthFrame

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma energy (W V x y u : E) {g ρ h e κ : ℝ} (hu : ‖u‖=1) (gp : 0≤g)
    (sepW : g≤⟪u,W⟫) (sepV : g≤⟪u,V⟫) (sepx : g≤⟪u,x⟫) (sepy : g≤⟪u,y⟫)
    (v1 : ‖V‖≤1) (ru : ρ≤1/2) (work : 2*⟪W,V⟫≤ρ*(1-‖V‖^2)+e)
    (weak : ⟪x,y⟫≤κ) (kn : 0≤κ)
    (touch : h*(⟪W,x⟫+⟪W,y⟫)+(⟪V,x⟫+⟪V,y⟫)≤e+max 0 (-⟪x,y⟫)/2) :
    (1-‖W‖^2)+(1-‖V‖^2)/2+(1-‖x‖^2)+(1-‖y‖^2)+
      2*(h-1)*(⟪W,x⟫+⟪W,y⟫)+max 0 (-⟪x,y⟫) ≤ 4-16*g^2+3*e+2*κ := by
  have sep : 4*g≤‖W+V+(x+y)‖ := by
    have l:=real_inner_le_norm u (W+V+(x+y))
    simp only [hu,one_mul,inner_add_right] at l
    linarith only [l,sepW,sepV,sepx,sepy]
  have cone:=pow_le_pow_left₀ (by positivity : 0≤4*g) sep 2
  rw [norm_add_sq_real (W+V) (x+y),norm_add_sq_real W V,norm_add_sq_real x y] at cone
  simp only [inner_add_left,inner_add_right] at cone
  have vw:=pow_le_pow_left₀ (norm_nonneg V) v1 2
  have slack:=mul_le_mul_of_nonneg_right ru (show 0≤1-‖V‖^2 by linarith only [vw])
  by_cases s : 0≤⟪x,y⟫
  · rw [max_eq_left (neg_nonpos.mpr s)] at touch ⊢
    nlinarith only [cone,work,slack,touch,weak]
  · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge s))] at touch ⊢
    nlinarith only [cone,work,slack,touch,kn]

lemma third {n : ℕ} (x : Fin n → E) (z : Fin n → ℝ) (zn : ∀ k,0≤z k) (zt : ∑ k,z k=1)
    (V W : E) (mix : V=∑ k,z k • x k) {d : ℝ} (deficit : 1-‖V‖^2+⟪W,V⟫≤d) :
    ∃ k,1-⟪V,x k⟫+⟪W,x k⟫≤d := by
  have self : (∑ k,z k*⟪V,x k⟫)=‖V‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rhs;rw [mix]
    simp only [inner_sum,real_inner_smul_right]
  have pair : (∑ k,z k*⟪W,x k⟫)=⟪W,V⟫ := by
    conv_rhs => rhs;rw [mix]
    simp only [inner_sum,real_inner_smul_right]
  have avg : (∑ k,z k*(1-⟪V,x k⟫+⟪W,x k⟫))≤d := by
    simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,zt,self,pair]
    exact deficit
  by_contra! miss
  obtain ⟨k,hk,hpos⟩ : ∃ k∈(Finset.univ:Finset (Fin n)),0<z k := by
    by_contra! no
    have zero:=Finset.sum_nonpos no
    linarith only [zt,zero]
  have cost:=Finset.sum_lt_sum (s:=Finset.univ) (f:=fun k=>z k*d)
    (g:=fun k=>z k*(1-⟪V,x k⟫+⟪W,x k⟫))
    (fun k _=>mul_le_mul_of_nonneg_left (miss k).le (zn k)) ⟨k,hk,mul_lt_mul_of_pos_left (miss k) hpos⟩
  rw [←Finset.sum_mul,zt,one_mul] at cost
  exact cost.not_ge avg

end LongTails.Proofs.SeparableLogisticFourthFrame
