import LongTails.Proofs.SeparableLogisticExtremeMargin.PhysicalCharge

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticTimerLift LongTails.Proofs.SeparableLogisticActiveLift
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def dimScale (F : Model k) (z : ℝ) := 2*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8))
noncomputable def tangentPoint (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (v : Site k→ℝ) : centerSpace F :=
  ⟨point F v-(massMean F v/Real.sqrt F.s) • axis F,by
    have hs := (Real.sqrt_pos.mpr F.hs).ne'
    constructor
    · simp only [map_sub,map_smul,show readings F (point F v)=v from prescribed F v]
      rw [show point F (readings F (axis F))=axis F from retr F _]
    · have h := inner_axis F hn (point F v)
      rw [prescribed] at h
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(projected F hn).1]
      field_simp;nlinarith only [h]⟩

lemma reconstruct (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (v : Site k→ℝ) (i : Site k) :
    massMean F v+⟪tangentPoint F hn v,centeredRow F hn i⟫=v i := by
  have a := (tangentPoint F hn v).property.2
  change massMean F v+⟪(tangentPoint F hn v).val,rowVec F i-Real.sqrt F.s • axis F⟫=_
  rw [inner_sub_right,real_inner_smul_right,a,mul_zero,sub_zero]
  change massMean F v+⟪point F v-(massMean F v/Real.sqrt F.s) • axis F,rowVec F i⟫=_
  rw [inner_sub_left,real_inner_smul_left,(projected F hn).2 i]
  have r := congrFun (prescribed F v) i
  change ⟪point F v,rowVec F i⟫=v i at r
  rw [r];field_simp [(Real.sqrt_pos.mpr F.hs).ne'];ring

lemma no_cancel (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (v : Site k→ℝ) (hv : ∀ i,0≤v i)
    {z : ℝ} (hz : 0<z) (hz' : z≤1) (hp : ∀ l,z≤F.π l) :
    ‖tangentPoint F hn v‖≤Real.sqrt (dimScale F z)*(massMean F v/z) := by
  have nn : 0≤massMean F v := Finset.sum_nonneg (fun i _ => mul_nonneg (F.hp _).le (hv i))
  have am : massMean F v≤massMean F v/z := (le_div_iff₀ hz).mpr (mul_le_of_le_one_right nn hz')
  apply centered F hn v hz hp (div_nonneg nn hz.le)
  intro i
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Site k => F.π j.1*v j)
    (fun j _ => mul_nonneg (F.hp _).le (hv j)) (Finset.mem_univ i)
  have r : v i≤massMean F v/z := (le_div_iff₀ hz).mpr <| (mul_le_mul_of_nonneg_left (hp i.1) (hv i)).trans (by simpa only [mul_comm (v i) (F.π i.1),massMean] using h)
  exact abs_le.mpr ⟨by linarith only [am,hv i],by linarith only [r,nn]⟩

lemma terminal_size (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (v : Site k→ℝ)
    {z b : ℝ} (hz : 0<z) (hp : ∀ l,z≤F.π l) (hb : 0≤b) (hbox : ∀ i,v i∈Set.Icc 0 b) :
    ‖tangentPoint F hn v‖≤Real.sqrt (dimScale F z)*b :=
  centered F hn v hz hp hb (range F hn v hbox).2

lemma roles {R z w h : ℝ} (hr : 1≤R) (hz : 0<z) (hz' : z≤1) (_hh : 0≤h)
    (seed : 65536*R*w≤h*z) (root : 262144*Real.sqrt R≤h*z) :
    let κ := z/(8*Real.sqrt R)
    0<κ ∧ κ≤1/4 ∧ 32768≤h*κ ∧ (2*Real.sqrt R*w)≤h*κ/4096 ∧
    ∀ A : ℝ, 0≤A → (Real.sqrt R*(A/z))*κ≤A/4 := by
  dsimp only
  have hhR : 0<Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
  have r1 : 1≤Real.sqrt R := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have rr := Real.sq_sqrt (by linarith : 0≤R)
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),?_,?_,?_⟩
  · field_simp;linarith only [root]
  · field_simp;nlinarith only [seed,rr,congrArg (fun x:ℝ => x*w) rr]
  · intro A hA;rw [show Real.sqrt R*(A/z)*(z/(8*Real.sqrt R))=A/8 by field_simp];linarith
end LongTails.Proofs.SeparableLogisticExtremeMargin.Chain

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticTimerLift LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def A (F : Model k) (x : ℕ→Node F) (r : ℕ) := massMean F (score F (x r))
noncomputable def Z (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (x : ℕ→Node F) (r : ℕ) :=
  tangentPoint F hn (score F (x r))
noncomputable def siteMass (F : Model k) (x : ℕ→Node F) (r : ℕ) (i : Site k) :=
  F.m i*Real.sigmoid (logits F x r i)

lemma nominal_step (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (x : ℕ→Node F)
    (T : ℕ) (hm : ∀ t<T,Move F (x t) (x (t+1))) (r : ℕ) (hr : r<T) :
    A F x r=A F x (r+1)+F.s*∑ i,siteMass F x r i ∧
    Z F hn x r=Z F hn x (r+1)+∑ i,siteMass F x r i • centeredRow F hn i := by
  have d := (dynamic F x T hm r hr).symm
  change w F (x r)=w F (x (r+1))+∑ i,siteMass F x r i • rowVec F i at d
  have av (j : ℕ) : Real.sqrt F.s*⟪w F (x j),axis F⟫=A F x j := by
    rw [inner_axis F hn,show readings F (w F (x j))=score F (x j) from prescribed ..];rfl
  have e := congrArg (fun W => Real.sqrt F.s*⟪W,axis F⟫) d
  rw [av,inner_add_left,mul_add,av,sum_inner] at e
  have δ (i : Site k) : ⟪siteMass F x r i • rowVec F i,axis F⟫=siteMass F x r i*Real.sqrt F.s := by
    rw [real_inner_smul_left,real_inner_comm,(projected F hn).2]
  simp_rw [δ] at e;rw [←Finset.sum_mul] at e
  have h := Real.sq_sqrt F.hs.le
  have ma : A F x r=A F x (r+1)+F.s*∑ i,siteMass F x r i := by
    rw [e];nlinarith only [congrArg (fun s : ℝ => s*∑ i,siteMass F x r i) h]
  refine ⟨ma,Subtype.ext ?_⟩
  change w F (x r)-(A F x r/Real.sqrt F.s) • axis F= w F (x (r+1))-(A F x (r+1)/Real.sqrt F.s) • axis F+_
  rw [d,ma]
  simp only [Submodule.coe_sum,SetLike.val_smul,centeredRow,smul_sub,smul_smul,Finset.sum_sub_distrib,←Finset.sum_smul,
    ←Finset.sum_mul,add_div,add_smul]
  have Q : (F.s*(∑ i,siteMass F x r i))/Real.sqrt F.s=(∑ i,siteMass F x r i)*Real.sqrt F.s := by
    rw [div_eq_iff (Real.sqrt_pos.mpr F.hs).ne'];nlinarith only [congrArg (fun s : ℝ => s*∑ i,siteMass F x r i) h]
  rw [Q];abel
end LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
