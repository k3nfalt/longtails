import LongTails.Proofs.SeparableLogisticRepeatedData
import LongTails.Proofs.SeparableLogisticHelperMultiplicity
import LongTails.Proofs.SeparableLogisticShadow

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticRepeatedData
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticHelperMultiplicity
open LongTails.Proofs.SeparableLogisticShadow
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRepeatedPath

variable {p : Params} {r m : ℕ}

lemma axial (x : Fin p.n → Point p) (u : Point p) (B g : ℝ)
    (hg : 0 ≤ g) (hu : ∀ i, ⟪u,x i⟫=g) (t : ℕ) :
    (p.n : ℝ)*g/2 ≤ ⟪u,point x B (t+1)⟫ := by
  induction t with
  | zero =>
    simp [point,inner_sum,real_inner_smul_right,hu]
    ring_nf
    rfl
  | succ t ih =>
    rw [point,inner_add_right,inner_sum]
    simp only [real_inner_smul_right,hu]
    exact ih.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => mul_nonneg (Real.sigmoid_nonneg _) hg)))

lemma from_iterate (index : (Fin r ⊕ Fin m) ≃ Fin p.n) (u : Point p) (v : Fin r → Point p)
    (t : Fin r → ℝ) (start : ℕ) {a s g B δ D E residual : ℝ} (ht : ∀ i,0≤t i) (hg : 0≤g)
    (ha : 0≤a) (ha' : a≤1) (hm : 0 < (m:ℝ)) (hB : 0 ≤ B)
    (hs : s=1-((r:ℝ)-1)*a) (hs' : 0 ≤ s)
    (hu : ‖u‖=1) (ho : ∀ i,⟪u,v i⟫=0) (hv : ∀ j i,⟪v j,v i⟫=column a j i-g^2)
    (l : List (Fin r)) (z w : Fin r → ℝ) (hcross : ∀ i, (m:ℝ)*|⟪make u v t g,g • u+v i⟫|≤1)
    (hinit : let y := fun i => g • u+v i
      let x := normalized index y (make u v t g)
      ∀ i,|⟪point x B (start+1),y i⟫-w i|≤residual)
    (htrace : trace a B δ E l z w) (e : ℕ → ℝ) (h0 : residual≤e 0)
    (hD : D≤(p.n:ℝ)*g^2/2)
    (he : ∀ j < l.length, Real.exp (-(B*((p.n:ℝ)*g^2/2)))+(1+r*B)*e j+E≤e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ i,|z i|)+((l.length:ℝ)-j)*(2*Real.log (2/δ)/B)+r*e j≤D) :
    let y := fun i => g • u+v i
    let x := normalized index y (make u v t g)
    ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*⟪point x B (start+j+1),y i⟫)) := by
  let y := fun i => g • u+v i
  let h := make u v t g
  let x := normalized index y h
  let Ψ := fun t i => ⟪point x B (start+t+1),y i⟫
  have hy (j i) : ⟪y j,y i⟫=column a j i := centered_gram a g u v hu ho hv i j
  have hu' (i) : ⟪u,x i⟫=g := by
    obtain ⟨k,rfl⟩ := index.surjective i
    cases k <;> simp [x,normalized,y,h,make,inner_add_right,inner_sub_right,inner_sum,real_inner_smul_right,ho,hu]
  have hpert (j : ℕ) (_ : j < l.length) (hM : (∑ i,|Ψ j i|)≤D) (i : Fin r) :
      |Ψ (j+1) i-scoreStep a B (Ψ j) i| ≤ Real.exp (-(B*((p.n:ℝ)*g^2/2))) := by
    let W := point x B (start+j+1)
    have hax : (p.n:ℝ)*g^2/2 ≤ g*⟪W,u⟫ := by
      rw [show ⟪W,u⟫=⟪u,W⟫ from real_inner_comm _ _]
      nlinarith only [mul_le_mul_of_nonneg_left (axial x u B g hg hu' (start+j)) hg]
    have hact (k) : ⟪W,y k⟫ ≤ (p.n:ℝ)*g^2/2 :=
      (le_abs_self (Ψ j k)).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (Ψ j k))
        (Finset.mem_univ k)).trans (hM.trans hD))
    have hpass := passive_score u W v t g _ ht hax hact
    have hsig : Real.sigmoid (-(B*⟪W,h⟫)) ≤ Real.exp (-(B*((p.n:ℝ)*g^2/2))) :=
      (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hpass hB)))
    have hstep : Ψ (j+1) i-scoreStep a B (Ψ j) i =
        Real.sigmoid (-(B*⟪W,h⟫))*((m : ℝ)*⟪h,y i⟫) := by
      change ⟪W+∑ k,Real.sigmoid (-(B*⟪W,x k⟫)) • x k,y i⟫-_=_
      rw [inner_add_left,sum_inner]
      simp only [real_inner_smul_left]
      rw [show (∑ k, Real.sigmoid (-(B*⟪W,x k⟫))*⟪x k,y i⟫)=_ from
        sum_rows index y h (fun v => Real.sigmoid (-(B*⟪W,v⟫))*⟪v,y i⟫)]
      simp only [hy,scoreStep,Ψ,W,nsmul_eq_mul]
      ring
    rw [hstep,abs_mul,abs_mul,abs_of_nonneg (Real.sigmoid_nonneg _),abs_of_pos hm]
    simpa using mul_le_mul hsig (hcross i) (mul_nonneg hm.le (abs_nonneg _)) ((Real.sigmoid_nonneg _).trans hsig)
  exact (shadow (d := residual) ha ha' (by simpa using (show ((r:ℝ)-1)*a≤1 by linarith)) hB htrace Ψ
    (by simpa only [Ψ,Nat.add_zero] using hinit) hpert e h0 (by simpa using he) (by simpa using hroom)).2

lemma follows (index : (Fin r ⊕ Fin m) ≃ Fin p.n) (u : Point p) (v : Fin r → Point p)
    (t : Fin r → ℝ) {a s g B δ D E : ℝ} (ht : ∀ i,0≤t i) (hg : 0≤g)
    (ha : 0≤a) (ha' : a≤1) (hm : 0 < (m:ℝ)) (hB : 0 ≤ B)
    (hs : s=1-((r:ℝ)-1)*a) (hs' : 0 ≤ s) (hs₁ : s≤1)
    (hu : ‖u‖=1) (ho : ∀ i,⟪u,v i⟫=0) (hv : ∀ j i,⟪v j,v i⟫=column a j i-g^2)
    (l : List (Fin r)) (z w : Fin r → ℝ) (hw : ∀ i,0≤w i ∧ 2*w i ≤ s)
    (hc : ∀ i,⟪make u v t g,g • u+v i⟫=(2*w i-s)/m)
    (htrace : trace a B δ E l z w) (e : ℕ → ℝ) (h0 : 0≤e 0)
    (hD : D≤(p.n:ℝ)*g^2/2)
    (he : ∀ j < l.length, Real.exp (-(B*((p.n:ℝ)*g^2/2)))+(1+r*B)*e j+E≤e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ i,|z i|)+((l.length:ℝ)-j)*(2*Real.log (2/δ)/B)+r*e j≤D) :
    let y := fun i => g • u+v i
    let x := normalized index y (make u v t g)
    ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*⟪point x B (j+1),y i⟫)) := by
  let y := fun i => g • u+v i
  let h := make u v t g
  let x := normalized index y h
  let Ψ := fun t i => ⟪point x B (t+1),y i⟫
  have hy (j i) : ⟪y j,y i⟫=column a j i := centered_gram a g u v hu ho hv i j
  have hsum (i : Fin r) : ∑ j,column a j i = s := by
    have hh := gram_sum a (fun _ : Fin r => (1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    rw [hh,hs]
    ring
  have hinit (i) : Ψ 0 i=w i := by
    simp only [Ψ,point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,sum_inner,real_inner_smul_left]
    rw [← Finset.mul_sum,show (∑ j,⟪x j,y i⟫)=(∑ j,⟪y j,y i⟫)+m • ⟪h,y i⟫ from
      sum_rows index y h (fun z => ⟪z,y i⟫)]
    simp only [hy,hsum,nsmul_eq_mul,h,y,hc]
    field_simp
    ring
  have hc' : ∀ i,(m:ℝ)*|⟪make u v t g,g • u+v i⟫|≤1 := by
    intro i
    change (m:ℝ)*|⟪h,y i⟫|≤1
    rw [show ⟪h,y i⟫=(2*w i-s)/m from hc i,abs_div,abs_of_pos hm,abs_of_nonpos (sub_nonpos.mpr (hw i).2)]
    field_simp
    nlinarith [hw i]
  have hh := from_iterate index u v t 0 ht hg ha ha' hm hB hs hs' hu ho hv l z w hc' (by
    change ∀ i, |Ψ 0 i-w i|≤0
    intro i
    simp [hinit]) htrace e h0 hD he hroom
  simpa only [Nat.zero_add] using hh

end LongTails.Proofs.SeparableLogisticRepeatedPath
