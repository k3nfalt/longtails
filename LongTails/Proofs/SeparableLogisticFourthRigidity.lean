import LongTails.Proofs.SeparableLogisticFourthFreeze

namespace LongTails.Proofs.SeparableLogisticFourthRigidity

open SeparableLogisticFourthFrame SeparableLogisticFourthConcentration
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isolate {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (q z : Fin n → ℝ)
    (weights : ∀ k,1/2≤q k) (zn : ∀ k,0≤z k) (zt : ∑ k,z k=1)
    (u W V : E) (hu : ‖u‖=1) (wu : ‖W‖≤1) (vu : ‖V‖≤1) (mix : V=∑ k,z k • x k)
    {S c g ρ h e κ : ℝ} (ss : ∑ k,q k=S) (sum : ∑ k,q k • x k=S • W)
    (large : (10:ℝ)^6≤n) (init : (n:ℝ)/2≤S) (cp : 0<c) (cg : c*g^2=1) (gp : 0<g)
    (range : (n:ℝ)*(c-4)≤61/10) (thermal : (n:ℝ)*(3*e+2*κ)≤1/10) (kn : 0≤κ)
    (sepx : ∀ k,g≤⟪u,x k⟫) (sepW : g≤⟪u,W⟫) (sepV : g≤⟪u,V⟫)
    (feas : ∀ k,0≤⟪W,x k⟫) (ru : ρ≤1/2) (hr : 2≤h)
    (work : 2*⟪W,V⟫≤ρ*(1-‖V‖^2)+e)
    (past : (S*‖W‖)^2≤(n:ℝ)^2/4+(n+1)*(S-n/2))
    {i j : Fin n} (ij : i≠j) (weak : ⟪x i,x j⟫≤κ)
    (ci : h*⟪W,x i⟫+⟪V,x i⟫≤e) (cj : h*⟪W,x j⟫+⟪V,x j⟫≤e+max 0 (-⟪x i,x j⟫)/2)
    (both : h*(⟪W,x i⟫+⟪W,x j⟫)+(⟪V,x i⟫+⟪V,x j⟫)≤e+max 0 (-⟪x i,x j⟫)/2) :
    S≤51*(n:ℝ)/100 ∧ 99/100≤‖W‖ ∧ 999/1000≤‖V‖^2 ∧
    9/10≤‖x i‖^2+⟪x i,x j⟫ ∧ 9/10≤‖x j‖^2+⟪x i,x j⟫ ∧
    ⟪V,x i⟫≤1/10 ∧ ⟪V,x j⟫≤1/10 ∧
    ∃ k,i≠k ∧ j≠k ∧ q i+q j+q k≤2 ∧
      99/100≤⟪V,x k⟫ ∧ ∀ a,i≠a → j≠a → k≠a → 3/4*‖W‖≤⟪W,x a⟫ := by
  let b:=max 0 (-⟪x i,x j⟫)
  let d:=4-16*g^2+3*e+2*κ
  have nr : 0<(n:ℝ) := by linarith only [large]
  have base : 4-16*g^2≤c-4 := by
    apply (mul_le_mul_iff_right₀ cp).mp
    nlinarith only [cg,sq_nonneg (c-4)]
  have nd : (n:ℝ)*d≤31/5 := by
    dsimp only [d];nlinarith only [thermal,range,mul_le_mul_of_nonneg_left base nr.le]
  have bound:=energy W V (x i) (x j) u hu gp.le sepW sepV (sepx i) (sepx j) vu ru work weak kn both
  change _≤d at bound
  have one (v : E) (hh : ‖v‖≤1) : 0≤1-‖v‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2]
  have wgap:=one W wu
  have vgap:=one V vu
  have igap:=one (x i) (hx i)
  have jgap:=one (x j) (hx j)
  have pitch : 0≤b := le_max_left _ _
  have wi:=feas i
  have wj:=feas j
  have cum := mul_le_mul_of_nonneg_right hr (add_nonneg wi wj)
  have raw : 1-‖W‖^2≤d ∧ 1-‖V‖^2≤2*d ∧ b≤d ∧ ⟪W,x i⟫≤d ∧ ⟪W,x j⟫≤d := by
    dsimp only [b] at pitch ⊢
    constructor <;> [skip;repeat' constructor] <;> nlinarith only [bound,cum,wi,wj,wgap,vgap,igap,jgap,pitch]
  obtain ⟨Wprice,Vprice,price,Iprice,Jprice⟩:=raw
  have fine : d≤1/10000 := by
    by_contra! large'
    nlinarith only [nd,mul_lt_mul_of_pos_left large' nr,large]
  have little : e≤1/1000 := by
    by_contra! no
    nlinarith only [thermal,mul_lt_mul_of_pos_left no nr,mul_nonneg nr.le kn,large]
  have high:=radial_bound large init (norm_nonneg W) wu past (le_refl (31/5:ℝ)) ((mul_le_mul_of_nonneg_left Wprice nr.le).trans nd)
  have dot : ⟪W,V⟫≤1/500 := by
    nlinarith only [work,mul_le_mul_of_nonneg_right ru vgap,Vprice,fine,little]
  have c0 := third x z zn zt V W mix (by linarith only [Vprice,fine,dot] : 1-‖V‖^2+⟪W,V⟫≤1/200)
  obtain ⟨k,hk⟩:=c0
  have vk := real_inner_le_norm V (x k)
  have unit:=mul_le_mul vu (hx k) (norm_nonneg _) zero_le_one
  have dk : ⟪W,x k⟫≤1/100 := by linarith only [hk,vk,unit]
  have hv : 99/100≤⟪V,x k⟫ := by linarith only [hk,feas k]
  have hn : 0≤h := by linarith only [hr]
  have ik : i≠k := by
    rintro rfl
    linarith only [ci,hv,mul_nonneg hn wi,little]
  have jk : j≠k := by
    rintro rfl
    change _≤e+b/2 at cj
    linarith only [cj,hv,mul_nonneg hn wj,price,fine,little]
  obtain ⟨qcap,cold⟩:=SeparableLogisticFourthFreeze.project x q weights S ss W sum hx high.2.1
    (by linarith only [high.2.2]) ij ik jk (by linarith only [Iprice,fine])
    (by linarith only [Jprice,fine]) dk
  have ig : 1-‖x i‖^2≤d ∧ 1-‖x j‖^2≤d := by
    constructor <;> nlinarith only [bound,cum,wi,wj,wgap,vgap,igap,jgap,pitch]
  have neg : -⟪x i,x j⟫≤b := le_max_right _ _
  change _≤e+b/2 at cj
  exact ⟨high.1,high.2.1,by linarith only [Vprice,fine],by linarith only [ig.1,price,neg,fine],
    by linarith only [ig.2,price,neg,fine],by linarith only [ci,mul_nonneg hn wi,little],
    by linarith only [cj,mul_nonneg hn wj,little,price,fine],k,ik,jk,qcap,hv,cold⟩

end LongTails.Proofs.SeparableLogisticFourthRigidity
