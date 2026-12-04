import LongTails.Proofs.SeparableLogisticFirstFaceTail
import LongTails.Proofs.SeparableLogisticFirstFacePrice

namespace LongTails.Proofs.SeparableLogisticFirstFaceAngle

open SeparableLogisticTrajectory SeparableLogisticFirstFaceEnergy SeparableLogisticFirstFaceConcentration
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma angle {n : ℕ} (x : Fin n → E) (u : E) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) {g c B θ m κ τ : ℝ}
    (gp : 0<g) (cp : 0<c) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (large : (10:ℝ)^6≤n) (bp : 0<B) (tp : 0<θ) (tau : 0<τ) (tau1 : τ≤1)
    (price : 10^5*τ≤2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)-c)
    (kp : 0≤κ) (smallK : n*κ≤1/100) (kt : κ≤τ) (heat : 2*n≤B*m)
    (window : 1/(B*θ)≤1/128) (therm : (n:ℝ)*θ+1/(B*θ)≤τ)
    (t : ℕ) (ht : 1≤t) (past : ∀ s,1≤s → s<t → m≤∑ k,weight x B s k)
    (budget : (n:ℝ)*(t:ℝ)*θ≤τ) (mass : (∑ i,weight x B t i)≤1/128)
    (i j : Fin n) (hit : θ≤weight x B (t+1) i) (now : θ≤weight x B t j) : κ≤⟪x i,x j⟫ := by
  by_contra! weak
  let w:=point x B t
  let S:=total x B t
  let k:ℝ:=n-2
  let l:=(k^2-2)/(2*(n:ℝ))
  let C:=2+(n:ℝ)^2/(k^2-2)
  let b:=max 0 (-⟪x i,x j⟫)
  have nr : 0<(n:ℝ) := by linarith only [large]
  change 10^5*τ≤C-c at price
  obtain ⟨k2,lp,ln,low,cu,mg⟩:=SeparableLogisticFirstFacePrice.geometry large cp cg
    (by linarith only [price,tau] : c≤C)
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
  have ci : ⟪w,x i⟫≤1/64 := by
    have step:=margin_touched x bp tp (t+1) i hit
    have mv:=(abs_le.mp (margin_move x B hx (Nat.le_succ t) i)).1
    rw [total_succ] at mv
    dsimp only [w];linarith only [step,mv,window,mass]
  have cj' : ⟪w,x j⟫≤1/64 := by linarith only [cj,window]
  obtain ⟨angle,sx,sy⟩:=SeparableLogisticFirstFaceRadial.radial (x i) (x j) w u large init gp.le hu
    (hx i) (hx j) (sep i) (sep j) sw mg nw weak.le smallK (by linarith only [ci,cj'])
  have bill:=energy x bp hx (by simpa using heat : 2*(Fintype.card (Fin n):ℝ)≤B*m) ht past
  simp only [Fintype.card_fin] at bill
  obtain ⟨early,aligned,deficit⟩:=concentration large init (norm_nonneg w) bill angle
  obtain ⟨ab,cold⟩:=SeparableLogisticFirstFaceFreeze.freeze x hx bp tp window ht ij large ci cj' early aligned deficit
  obtain ⟨score,other⟩:=SeparableLogisticFirstFaceTail.prices x hx ij bp tp t hit (budget.trans tau1)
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
  have core:=SeparableLogisticFirstFaceBoundary.support (x i) (x j) w α β ab lp bn tau.le sx sy z
    (by linarith only [score,therm] : ⟪w,x i⟫≤τ+b) (by linarith only [cj,et,bn] : ⟪w,x j⟫≤τ+b) other
  have dual:=SeparableLogisticFirstFaceRadial.cone (x i) (x j) w u sp.le gp.le (by linarith only [lp] : 0≤l) hu (sep i) (sep j) sw
  have lc : 0≤2*l^2-1/2 := by nlinarith only [lp,sq_nonneg (l-8)]
  change 8≤l at lp
  change l≤(n:ℝ) at ln
  change (n:ℝ)^2/8≤(k^2-2)/4 at low
  change ‖w+l • (x i+x j)‖^2≤k^2/4+((n:ℝ)+1)*((n:ℝ)*(t:ℝ)*θ)+2*(l^2-1/4)+
    (2*l^2-1/2)*κ+(4+4*l)*τ at core
  exact SeparableLogisticFirstFacePrice.deficit (k:=k) (l:=l) (C:=C) (V:=‖w+l • (x i+x j)‖^2) (by linarith only [large] : 2≤(n:ℝ))
    lp ln low cp cu init tau price (SeparableLogisticFirstFaceBoundary.scale nr k2)
    (by nlinarith only [mul_le_mul_of_nonneg_left dual cp.le,congrArg (fun z:ℝ=>z*(S+2*l)^2) cg])
    (by nlinarith only [core,mul_le_mul_of_nonneg_left kt lc,
      mul_le_mul_of_nonneg_left budget (show 0≤(n:ℝ)+1 by positivity)])

end LongTails.Proofs.SeparableLogisticFirstFaceAngle
