import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticAuxSpace

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticIncidence
open scoped RealInnerProductSpace

variable {k : ℕ}

noncomputable def cal (F : Model k) (c : Site k → ℝ) (a : ℝ) := calibrator (fun i => F.π i.1) F.s c a
noncomputable def perp (F : Model k) := cal F (fun _ => 0) 1
noncomputable def mean (F : Model k) := ∑ i : Site k,F.π i.1 • rowVec F i

lemma evaluation (F : Model k) (c : Site k → ℝ) (a : ℝ) (i : Site k) : ⟪cal F c a,rowVec F i⟫=c i :=
  prescribed _ _ F.hs (fun _i => F.hp _) _ _ i

lemma cal_sub (F : Model k) (c d : Site k → ℝ) (a b : ℝ) :
    cal F c a-cal F d b=cal F (fun i => c i-d i) (a-b) := by
  ext j
  rcases j with i|j
  · change Real.sqrt (F.π i.1/F.s)*c i-Real.sqrt (F.π i.1/F.s)*d i=Real.sqrt (F.π i.1/F.s)*(c i-d i); ring
  · rcases j with j|u <;> simp [cal,calibrator]

lemma last (F : Model k) (c : Site k → ℝ) (a : ℝ) : ⟪perp F,cal F c a⟫=a := by
  change (∑ j,cal F c a j*perp F j)=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [perp,cal,calibrator]

lemma diameter (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) {M : ℝ} (hM : 0 ≤ M)
    (c : Site k → ℝ) (hc : ∀ i,|c i| ≤ M) :
    ‖cal F c 0‖ ≤ M/Real.sqrt F.s := by
  have h := length_calibrator (fun i : Site k => F.π i.1) F.hs (fun i => (F.hp _).le) c 0
  simp only [zero_pow (by decide : 2≠0),add_zero] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (F.hp i.1).le)
  simp only [sq_abs,← Finset.sum_mul,hnorm,one_mul] at hs
  have hq := (div_le_div_of_nonneg_right hs F.hs.le)
  have heq : (M/Real.sqrt F.s)^2=M^2/F.s := by rw [div_pow,Real.sq_sqrt F.hs.le]
  change ‖cal F c 0‖^2=_ at h
  nlinarith only [h,hq,heq,norm_nonneg (cal F c 0),div_nonneg hM (Real.sqrt_nonneg F.s)]

lemma mean_score (F : Model k) (j : Site k) : ⟪mean F,rowVec F j⟫=F.s := by
  rw [mean,sum_inner,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),real_inner_smul_left,product,ite_eq_left rfl,mul_one]
  have ht (i : Site k) (hi : i ∈ Finset.univ.erase j) : ⟪F.π i.1 • rowVec F i,rowVec F j⟫= -(F.π i.1*F.K i j) := by
    rw [real_inner_smul_left,product,ite_eq_right (Finset.mem_erase.mp hi).1]; ring
  have hh := F.bal j
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),
    show F.K j j=0 from SeparableLogisticLevelGram.diagonal ..,mul_zero,add_zero] at hh
  rw [Finset.sum_congr rfl ht,Finset.sum_neg_distrib,hh]; ring

noncomputable def separator (F : Model k) := ((1/2)/Real.sqrt F.s) • mean F+(Real.sqrt 3/2) • perp F

lemma geom (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) :
    ‖mean F‖^2=F.s ∧ ‖perp F‖=1 ∧ ⟪mean F,perp F⟫=0 ∧ ‖separator F‖=1 ∧
      ∀ i,⟪separator F,rowVec F i⟫=Real.sqrt F.s/2 := by
  have hm : ‖mean F‖^2=F.s := by
    rw [← real_inner_self_eq_norm_sq,show ⟪mean F,mean F⟫= ⟪mean F,∑ i : Site k,F.π i.1 • rowVec F i⟫ from rfl,inner_sum]
    simp only [real_inner_smul_right,mean_score,← Finset.sum_mul,hnorm,one_mul]
  have hp (i : Site k) : ⟪perp F,rowVec F i⟫=0 := evaluation F _ _ _
  have hperp : ‖perp F‖=1 := by
    have hh : ⟪perp F,perp F⟫=1 := last F _ _
    rw [real_inner_self_eq_norm_sq] at hh; nlinarith [norm_nonneg (perp F)]
  have hcross : ⟪mean F,perp F⟫=0 := by
    rw [real_inner_comm,mean,inner_sum]; simp only [real_inner_smul_right,hp,mul_zero,Finset.sum_const_zero]
  have hs := Real.sq_sqrt F.hs.le
  have hsp := Real.sqrt_pos.mpr F.hs
  have h₃ := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  refine ⟨hm,hperp,hcross,?_,?_⟩
  · have h : ‖separator F‖^2=1 := by
      dsimp only [separator]; rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hcross,mul_zero,mul_zero,mul_zero,add_zero,
        norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hperp,mul_one,mul_pow,sq_abs,sq_abs,hm,div_pow,div_pow,hs,div_pow,h₃]
      field_simp [F.hs.ne']; ring
    nlinarith only [h,norm_nonneg (separator F)]
  · intro i; rw [separator,inner_add_left,real_inner_smul_left,real_inner_smul_left,mean_score,hp,mul_zero,add_zero]
    field_simp [hsp.ne']; nlinarith only [hs]

lemma separator_helper (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) (c : Site k → ℝ)
    (hc : ‖cal F c 0‖ ≤ 1/16) : 1/3 ≤ ⟪separator F,cal F c (1/2)⟫ ∧ ‖cal F c (1/2)‖ ≤ 1 ∧
      1/4 ≤ ‖cal F c (1/2)‖^2 := by
  have inner_mean (a : ℝ) : ⟪mean F,cal F c a⟫=∑ i : Site k,F.π i.1*c i := by
    rw [mean,sum_inner]
    exact Finset.sum_congr rfl (fun i _ => by rw [real_inner_smul_left,real_inner_comm,evaluation])
  have score (a : ℝ) : ⟪separator F,cal F c a⟫ =
      ((1/2)/Real.sqrt F.s)*(∑ i : Site k,F.π i.1*c i)+(Real.sqrt 3/2)*a := by
    rw [separator,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_mean,last]
  have norm_sq (a : ℝ) : ‖cal F c a‖^2=(∑ i : Site k,F.π i.1*(c i)^2)/F.s+a^2 :=
    length_calibrator (fun i : Site k => F.π i.1) F.hs (fun i => (F.hp i.1).le) c a
  have shift : ‖cal F c (1/2)‖^2=‖cal F c 0‖^2+1/4 := by rw [norm_sq,norm_sq]; ring
  have projection := abs_real_inner_le_norm (separator F) (cal F c 0)
  rw [(geom F hnorm).2.2.2.1,one_mul,score] at projection
  refine ⟨?_,?_,?_⟩
  · rw [score]
    have h3 : (5/3:ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤3),Real.sqrt_nonneg 3]
    linarith only [(abs_le.mp (projection.trans hc)).1,h3]
  · nlinarith only [shift,pow_le_pow_left₀ (norm_nonneg _) hc 2,norm_nonneg (cal F c (1/2))]
  · linarith only [shift,sq_nonneg ‖cal F c 0‖]

end LongTails.Proofs.SeparableLogisticAuxSpace

namespace LongTails.Proofs.SeparableLogisticEndpointMap

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticAuxSpace
open scoped RealInnerProductSpace

variable {k : ℕ}

structure Batch (F : Model k) where
  h : ℝ
  g : ℝ
  μ : ℝ
  ν : ℝ
  α : ℝ
  target : Site k → ℝ
  hh : 0 < h
  hg : 0 < g
  small : g ≤ 1/4096
  hscale : 1/h ≤ g^2 ∨ ((∀ i,1/8 ≤ target i) ∧ 128 ≤ h*g)
  leak : F.s=4*g^2
  hμ : 0 ≤ μ
  hν : 1/4 ≤ ν
  hα : 0 ≤ α
  sum : μ+ν+α=1
  norm : (∑ i : Site k,F.π i.1)=1
  floor : ∀ i,0 ≤ target i
  cap : ∀ i,target i ≤ h*g/1024
  mass : ∀ i : Site k,F.m i=h*μ*F.π i.1

noncomputable def coord {F : Model k} (B : Batch F) (p : Site k → ℝ) (i : Site k) :=
  (2*(B.target i+p i)/B.h-B.μ*F.s-B.α*B.g^2)/B.ν

noncomputable def helper {F : Model k} (B : Batch F) (p : Site k → ℝ) := cal F (coord B p) (1/2)
noncomputable def anchor {F : Model k} (B : Batch F) := B.g • separator F
noncomputable def aux {F : Model k} (B : Batch F) (p : Site k → ℝ) (j : Bool) :=
  if j then helper B p else anchor B
noncomputable def fraction {F : Model k} (B : Batch F) (j : Bool) := if j then B.ν else B.α
noncomputable def first {F : Model k} (B : Batch F) (p : Site k → ℝ) :=
  (B.h/2) • (B.μ • mean F+B.ν • helper B p+B.α • anchor B)

lemma root {F : Model k} (B : Batch F) : Real.sqrt F.s=2*B.g := by
  rw [B.leak,show 4*B.g^2=(2*B.g)^2 by ring,Real.sqrt_sq (by linarith [B.hg])]

lemma ranges {F : Model k} (B : Batch F) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8) (i : Site k) :
    -(8*F.s) ≤ coord B p i ∧ |coord B p i| ≤ B.g/8 := by
  have hn : 0 < B.ν := by linarith [B.hν]
  have hμ : B.μ ≤ 1 := by linarith [B.sum,B.hν,B.hα]
  have hα : B.α ≤ 1 := by linarith [B.sum,B.hν,B.hμ]
  have hp' := abs_le.mp (hp i)
  have h₀ : -(B.g^2/4) ≤ 2*(B.target i+p i)/B.h := by
    rcases B.hscale with h|h
    · calc
        _ ≤ -(1/4)/B.h := by linarith only [h,show -(1/4:ℝ)/B.h= -(1/B.h)/4 by ring]
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [B.floor i,hp'.1]) B.hh.le
    · apply le_trans (b := 0) (by nlinarith only [sq_nonneg B.g])
      exact div_nonneg (by linarith only [h.1 i,hp'.1]) B.hh.le
  have h₁ : 2*(B.target i+p i)/B.h ≤ B.g/256+B.g^2/4 := by
    have hh : 2*(B.target i+p i)/B.h ≤ (B.h*B.g/512+1/4)/B.h :=
      div_le_div_of_nonneg_right (by linarith only [B.cap i,hp'.2]) B.hh.le
    rw [add_div,show B.h*B.g/512/B.h=B.g/512 by field_simp [B.hh.ne']] at hh
    rcases B.hscale with h|h
    · linarith only [hh,h,B.hg,show (1/4:ℝ)/B.h=(1/B.h)/4 by ring]
    · have hc : (1/4:ℝ)/B.h ≤ B.g/512 := (div_le_iff₀ B.hh).mpr (by nlinarith only [h.2])
      linarith only [hh,hc,sq_nonneg B.g]
  have hlow : -(8*F.s) ≤ coord B p i := by
    rw [coord,le_div_iff₀ hn,B.leak]
    nlinarith only [h₀,mul_le_mul_of_nonneg_right hμ (sq_nonneg B.g),mul_le_mul_of_nonneg_right hα (sq_nonneg B.g),
      mul_le_mul_of_nonneg_right B.hν (sq_nonneg B.g)]
  refine ⟨hlow,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [B.leak] at hlow
    nlinarith only [hlow,mul_le_mul_of_nonneg_left B.small B.hg.le]
  · rw [coord,div_le_iff₀ hn,B.leak]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left B.small B.hg.le,mul_le_mul_of_nonneg_left B.hν B.hg.le,
      mul_nonneg B.hμ (sq_nonneg B.g),mul_nonneg B.hα (sq_nonneg B.g)]

lemma weighted_helper_change {F : Model k} (B : Batch F) (p q : Site k → ℝ) :
    (B.h/2*B.ν) • (helper B p-helper B q)=cal F (fun i => p i-q i) 0 := by
  have hν : 0 < B.ν := by linarith only [B.hν]
  rw [helper,helper,cal_sub,sub_self]
  ext j
  rcases j with i|j
  · change B.h/2*B.ν*(Real.sqrt (F.π i.1/F.s)*(coord B p i-coord B q i)) = _
    change _ = Real.sqrt (F.π i.1/F.s)*(p i-q i)
    dsimp only [coord]; field_simp [B.hh.ne',hν.ne']; ring
  · rcases j with j|u <;> simp [cal,calibrator]

lemma first_change {F : Model k} (B : Batch F) (p q : Site k → ℝ) :
    first B p-first B q=cal F (fun i => p i-q i) 0 := by
  rw [← weighted_helper_change B p q]
  simp only [first,mul_smul,smul_add,smul_sub]; abel

lemma lipschitz {F : Model k} (B : Batch F) (p q : Site k → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i,|p i-q i| ≤ D) : ‖helper B p-helper B q‖ ≤ 4*D/(B.h*B.g) := by
  have estimate := diameter F B.norm hD (fun i => p i-q i) hd
  have weight : 0 ≤ B.h/2*B.ν := by positivity [B.hh,B.hν]
  rw [← weighted_helper_change B p q,norm_smul,Real.norm_eq_abs,abs_of_nonneg weight,root B] at estimate
  rw [le_div_iff₀ (by positivity [B.hg] : 0 < 2*B.g)] at estimate
  rw [le_div_iff₀ (mul_pos B.hh B.hg)]
  nlinarith only [estimate,mul_le_mul_of_nonneg_right B.hν (mul_nonneg (mul_pos B.hh B.hg).le (norm_nonneg (helper B p-helper B q)))]

lemma geometry {F : Model k} (B : Batch F) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8) :
    (∀ j,‖aux B p j‖ ≤ 1) ∧ 1/4 ≤ ‖helper B p‖^2 ∧ 1/3 ≤ ⟪separator F,helper B p⟫ ∧
      ∀ i : Site k,⟪first B p,rowVec F i⟫=B.target i+p i := by
  have hh := diameter F B.norm (show 0 ≤ B.g/8 by linarith [B.hg]) _ (fun i => (ranges B p hp i).2)
  rw [root B,show B.g/8/(2*B.g)=1/16 by field_simp [B.hg.ne']; norm_num] at hh
  obtain ⟨hm,hu,hl⟩ := separator_helper F B.norm (coord B p) hh
  have hn : 0 < B.ν := by linarith [B.hν]
  refine ⟨?_,hl,hm,?_⟩
  · intro j; cases j
    · change ‖B.g • separator F‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos B.hg,(geom F B.norm).2.2.2.1,mul_one]; linarith [B.small]
    · exact hu
  · intro i
    rw [first,real_inner_smul_left,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,anchor,real_inner_smul_left,mean_score,(geom F B.norm).2.2.2.2,root B,helper,SeparableLogisticAuxSpace.evaluation,coord,B.leak]
    field_simp [B.hh.ne',hn.ne']; ring

end LongTails.Proofs.SeparableLogisticEndpointMap

namespace LongTails.Proofs.SeparableLogisticAuxStart

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxSpace
open scoped RealInnerProductSpace

variable {k : ℕ} {F : Model k}

lemma bounds (B : Batch F) : B.μ ≤ 1 ∧ B.ν ≤ 1 ∧ B.α ≤ 1 ∧ 0 ≤ B.ν ∧ F.s ≤ 1/1024 := by
  refine ⟨by linarith [B.sum,B.hν,B.hα],by linarith [B.sum,B.hμ,B.hα],by linarith [B.sum,B.hμ,B.hν],
    by linarith [B.hν],?_⟩
  rw [B.leak]; nlinarith only [pow_le_pow_left₀ B.hg.le B.small 2]

lemma mass_bounds (B : Batch F) (j : Bool) : 0 ≤ fraction B j ∧ fraction B j ≤ 1 := by
  cases j
  · exact ⟨B.hα,(bounds B).2.2.1⟩
  · exact ⟨(bounds B).2.2.2.1,(bounds B).2.1⟩

lemma inner_anchor (B : Batch F) (i : Site k) : ⟪rowVec F i,anchor B⟫=B.g^2 := by
  rw [real_inner_comm,anchor,real_inner_smul_left,(geom F B.norm).2.2.2.2,root B]; ring

lemma inner_helper (B : Batch F) (p : Site k → ℝ) (i : Site k) : ⟪rowVec F i,helper B p⟫=coord B p i := by
  rw [real_inner_comm]; exact evaluation F _ _ _

lemma first_norm (B : Batch F) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8) : ‖first B p‖ ≤ B.h := by
  have hg := geometry B p hp
  have hm := (geom F B.norm).1
  have hμ : ‖mean F‖ ≤ 1 := by nlinarith only [hm,(bounds B).2.2.2.2,norm_nonneg (mean F)]
  have hh : ‖helper B p‖ ≤ 1 := hg.1 true
  have ha : ‖anchor B‖ ≤ 1 := hg.1 false
  rw [first,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [B.hh] : 0 ≤ B.h/2)]
  have hz := norm_add_le (B.μ • mean F+B.ν • helper B p) (B.α • anchor B)
  have hz' := norm_add_le (B.μ • mean F) (B.ν • helper B p)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg B.hμ,abs_of_nonneg (bounds B).2.2.2.1,abs_of_nonneg B.hα] at hz hz'
  have hnorm : ‖B.μ • mean F+B.ν • helper B p+B.α • anchor B‖ ≤ 1 := by
    linarith only [hz,hz',B.sum,mul_le_mul_of_nonneg_left hμ B.hμ,
      mul_le_mul_of_nonneg_left hh (bounds B).2.2.2.1,mul_le_mul_of_nonneg_left ha B.hα]
  linarith only [mul_le_mul_of_nonneg_left hnorm (by linarith [B.hh] : 0 ≤ B.h/2),B.hh]

lemma first_difference (B : Batch F) (p q : Site k → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i,|p i-q i| ≤ D) : ‖first B p-first B q‖ ≤ 2*D/B.g := by
  rw [first_change]
  have estimate := diameter F B.norm hD (fun i => p i-q i) hd
  rw [root B] at estimate
  apply estimate.trans
  rw [div_le_div_iff₀ (by positivity [B.hg]) B.hg]
  nlinarith only [mul_nonneg hD B.hg.le]

lemma initial_scores (B : Batch F) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8) :
    B.h/64 ≤ ⟪first B p,helper B p⟫ ∧ B.h*B.g/24 ≤ ⟪first B p,anchor B⟫ := by
  have hg := geometry B p hp
  have haa : ⟪anchor B,helper B p⟫ ≥ B.g/3 := by
    rw [anchor,real_inner_smul_left]; linarith only [mul_le_mul_of_nonneg_left hg.2.2.1 B.hg.le]
  have hm : -(8*F.s) ≤ ⟪mean F,helper B p⟫ := by
    rw [mean,sum_inner]; simp only [real_inner_smul_left,inner_helper]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (ranges B p hp i).1 (F.hp i.1).le)
    simpa only [← Finset.sum_mul,B.norm,one_mul] using h
  have ha : ⟪mean F,anchor B⟫=B.g^2 := by
    rw [mean,sum_inner]; simp only [real_inner_smul_left,inner_anchor,← Finset.sum_mul,B.norm,one_mul]
  have hx := (bounds B).1
  have hF := (bounds B).2.2.2.2
  constructor
  · rw [first,real_inner_smul_left,inner_add_left,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hl : 1/32 ≤ B.μ*⟪mean F,helper B p⟫+B.ν*‖helper B p‖^2+B.α*⟪anchor B,helper B p⟫ := by
      nlinarith only [mul_le_mul_of_nonneg_left hm B.hμ,mul_le_mul_of_nonneg_right hx F.hs.le,hF,
        mul_le_mul B.hν hg.2.1 (by norm_num : (0:ℝ)≤1/4) (bounds B).2.2.2.1,
        mul_nonneg B.hα (show 0 ≤ ⟪anchor B,helper B p⟫ by linarith [B.hg])]
    linarith only [mul_le_mul_of_nonneg_left hl (by linarith [B.hh] : 0 ≤ B.h/2)]
  · rw [first,real_inner_smul_left,inner_add_left,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_left,ha,show ⟪helper B p,anchor B⟫=⟪anchor B,helper B p⟫ from real_inner_comm ..,real_inner_self_eq_norm_sq]
    have hl : B.g/12 ≤ B.μ*B.g^2+B.ν*⟪anchor B,helper B p⟫+B.α*‖anchor B‖^2 := by
      nlinarith only [mul_nonneg B.hμ (sq_nonneg B.g),mul_nonneg B.hα (sq_nonneg ‖anchor B‖),
        mul_le_mul B.hν haa (by linarith [B.hg] : 0 ≤ B.g/3) (bounds B).2.2.2.1]
    linarith only [mul_le_mul_of_nonneg_left hl (by linarith [B.hh] : 0 ≤ B.h/2)]

end LongTails.Proofs.SeparableLogisticAuxStart
