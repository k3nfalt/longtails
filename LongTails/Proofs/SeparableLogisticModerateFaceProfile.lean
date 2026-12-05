import LongTails.Proofs.SeparableLogisticModerateFaceHistory
import LongTails.Proofs.SeparableLogisticFirstFaceTail
import LongTails.Proofs.SeparableLogisticFirstFacePrice

import LongTails.Proofs.SeparableLogisticFirstFaceReserve

namespace LongTails.Proofs.SeparableLogisticModerateFaceProfile

open SeparableLogisticTrajectory SeparableLogisticFirstFaceEnergy SeparableLogisticFirstFaceConcentration
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma profile {n : ℕ} (x : Fin n → E) (u : E) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) {g c B θ m κ τ : ℝ}
    (gp : 0<g) (base : 3≤c) (upper : c≤16/5) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (large : (14:ℝ)≤n) (bp : 0<B) (tp : 0<θ) (tau : 0<τ) (tau1 : τ≤1/2048)
    (price : (n:ℝ)*(c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))≤1/100)
    (kp : 0≤κ) (smallK : n*κ≤1/1000) (kt : κ≤τ) (heat : 200*n≤B*m)
    (window : 1/(B*θ)≤1/2048) (therm : (n:ℝ)*θ+1/(B*θ)≤τ)
    (t : ℕ) (ht : 1≤t) (past : ∀ s,1≤s → s<t → m≤∑ k,weight x B s k)
    (budget : (n:ℝ)*(t:ℝ)*θ≤τ) (mass : (∑ i,weight x B t i)≤1/4096)
    (i j : Fin n) (hit : θ≤weight x B (t+1) i) (now : θ≤weight x B t j) (weak : ⟪x i,x j⟫<κ) :
    i≠j ∧ coeff x B t i+coeff x B t j≤2 ∧
    (∀ k,i≠k → j≠k → ∀ s,1≤s → s≤t → weight x B s k≤θ) ∧
    max 0 (-⟪x i,x j⟫) ≤ 1000*(max 0 (c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))+τ) := by
  have cp : 0<c := by linarith only [base]
  let w:=point x B t
  let S:=total x B t
  let k:ℝ:=n-2
  let l:=(k^2-2)/(2*(n:ℝ))
  let C:=2+(n:ℝ)^2/(k^2-2)
  let b:=max 0 (-⟪x i,x j⟫)
  have nr : 0<(n:ℝ) := by linarith only [large]
  change (n:ℝ)*(c-C)≤1/100 at price
  have cu : c≤4 := by linarith
  have first:=initial x B
  rw [Fintype.card_fin] at first
  have init : (n:ℝ)/2≤S := first ▸ total_mono x B ht
  have sp : 0<S := by linarith only [nr,init]
  have nw : ‖w‖≤S := by
    have h:=norm_diff_le x B hx (Nat.zero_le t)
    change ‖point x B t‖≤total x B t
    simpa only [point,sub_zero,total,coeff,Finset.range_zero,Finset.sum_empty,Finset.sum_const_zero] using h
  have sw : g*S≤⟪u,w⟫ := by
    rw [show w=∑ k,coeff x B t k • x k from point_eq x B t]
    change g*(∑ k,coeff x B t k)≤_
    simp only [Finset.mul_sum,inner_sum,real_inner_smul_right]
    apply Finset.sum_le_sum
    intro a _
    simpa only [mul_comm g] using mul_le_mul_of_nonneg_left (sep a) (coeff_nonneg x B t a)
  have ij : i≠j := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq] at weak
    have gz:=mul_le_mul_of_nonneg_right cu (sq_nonneg g)
    have sz:=real_inner_le_norm u (x i)
    rw [hu,one_mul] at sz
    have kb : κ<1/4 := by
      by_contra! high
      nlinarith only [mul_le_mul_of_nonneg_left high nr.le,smallK,large]
    nlinarith only [gz,cg,kb,weak,pow_le_pow_left₀ gp.le ((sep i).trans sz) 2]
  have cj:=margin_touched x bp tp t j now
  have ci : ⟪w,x i⟫≤1/1024 := by
    have step:=margin_touched x bp tp (t+1) i hit
    have mv:=(abs_le.mp (margin_move x B hx (Nat.le_succ t) i)).1
    rw [total_succ] at mv
    dsimp only [w];linarith only [step,mv,window,mass]
  have cj' : ⟪w,x j⟫≤1/1024 := by linarith only [cj,window]
  have tiny : n*θ≤1/100 := by linarith only [therm,tau1,show 0<1/(B*θ) by positivity]
  obtain ⟨h21,ab,cold⟩:=LogisticUniformModerateFaceHistory.history x hx u hu gp cg sep base upper
    large price bp tp heat window tiny kp smallK ht past ij weak.le ci cj'
  have big : (21:ℝ)≤n := by exact_mod_cast h21
  have nsq := mul_le_mul_of_nonneg_right big nr.le
  have k2 : 2<k^2 := by dsimp only [k];nlinarith only [big,nsq]
  have low : (n:ℝ)^2/8≤(k^2-2)/4 := by dsimp only [k];nlinarith only [big,nsq]
  have lp : 8≤l := (le_div_iff₀ (by positivity)).mpr (by dsimp only [k];nlinarith only [big,nsq])
  have ln : l≤n := (div_le_iff₀ (by positivity)).mpr (by dsimp only [k];nlinarith only [big,nsq])
  have both : 2*g≤‖x i+x j‖ := by
    have dot:=real_inner_le_norm u (x i+x j)
    rw [hu,one_mul,inner_add_right] at dot
    linarith only [dot,sep i,sep j]
  have norm : 1≤‖x i+x j‖^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0≤2*g) both 2,cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g)]
  have sum:=norm
  rw [norm_add_sq_real] at sum
  have sx : 0≤⟪x i+x j,x i⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (x i) (x j)]
    nlinarith only [sum,pow_le_pow_left₀ (norm_nonneg _) (hx j) 2,sq_nonneg ‖x i‖]
  have sy : 0≤⟪x i+x j,x j⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq]
    nlinarith only [sum,pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,sq_nonneg ‖x j‖]
  obtain ⟨score,other⟩:=SeparableLogisticFirstFaceTail.prices x hx ij bp tp t hit (by linarith only [budget,tau1])
    (fun a ia ja=>⟨(cold a ia ja).1 t ht le_rfl,(cold a ia ja).2⟩)
  have α:=SeparableLogisticTriple.initial_weight x B t ht i
  have β:=SeparableLogisticTriple.initial_weight x B t ht j
  have bn : 0≤b := le_max_left _ _
  have et : 1/(B*θ)≤τ := by linarith only [therm,mul_nonneg nr.le tp.le]
  have z : ‖x i+x j‖^2≤2-2*b+2*κ := by
    rw [norm_add_sq_real]
    dsimp only [b]
    rcases le_total 0 (-⟪x i,x j⟫) with neg|pos
    · rw [max_eq_right neg];nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hx j) 2,kp]
    · rw [max_eq_left pos];nlinarith only [weak,pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hx j) 2]
  have core:=SeparableLogisticFirstFaceReserve.support_credit (x i) (x j) w α β ab lp bn tau.le sx sy z
    (by linarith only [score,therm] : ⟪w,x i⟫≤τ+b) (by linarith only [cj,et,bn] : ⟪w,x j⟫≤τ+b) other
  have dual:=SeparableLogisticFirstFaceRadial.cone (x i) (x j) w u sp.le gp.le (by linarith only [lp] : 0≤l) hu (sep i) (sep j) sw
  have lc : 0≤2*l^2-1/2 := by nlinarith only [lp,sq_nonneg (l-8)]
  change 8≤l at lp
  change l≤(n:ℝ) at ln
  change (n:ℝ)^2/8≤(k^2-2)/4 at low
  change ‖w+l • (x i+x j)‖^2+l^2*b≤k^2/4+((n:ℝ)+1)*((n:ℝ)*(t:ℝ)*θ)+2*(l^2-1/4)+
    (2*l^2-1/2)*κ+(4+4*l)*τ at core
  have lbound : (n:ℝ)/4≤l := by
    dsimp only [l]
    apply (le_div_iff₀ (by positivity : 0<2*(n:ℝ))).mpr
    nlinarith only [low]
  have kbound : k^2≤(n:ℝ)^2 := by dsimp only [k];nlinarith only [large]
  refine ⟨ij,ab,fun k ik jk=>(cold k ik jk).1,?_⟩
  exact SeparableLogisticFirstFaceReserve.credit (k:=k) (l:=l) (C:=C) (b:=b) (V:=‖w+l • (x i+x j)‖^2)
    (by linarith only [large] : 2≤(n:ℝ)) lbound ln kbound (by linarith only [base]) cu init tau.le bn
    (SeparableLogisticFirstFaceBoundary.scale nr k2)
    (by nlinarith only [mul_le_mul_of_nonneg_left dual cp.le,congrArg (fun z:ℝ=>z*(S+2*l)^2) cg])
    (by nlinarith only [core,mul_le_mul_of_nonneg_left kt lc,
      mul_le_mul_of_nonneg_left budget (show 0≤(n:ℝ)+1 by positivity)])

end LongTails.Proofs.SeparableLogisticModerateFaceProfile
