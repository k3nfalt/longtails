import LongTails.Proofs.SeparableLogisticCopiedHelper
import LongTails.Proofs.SeparableLogisticShadow
import LongTails.Proofs.SeparableLogisticInstances
import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.Proofs.SeparableLogisticExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticShadow
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticHelperInvariant
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCopiedData

section Path

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def path (y : ι → E) (h : E) (N B : ℝ) : ℕ → E
  | 0 => (1/2:ℝ) • ((∑ j,y j)+N • h)
  | t+1 =>
    let w := path y h N B t
    w + (∑ i, Real.sigmoid (-(B*⟪w,y i⟫)) • y i) + (N*Real.sigmoid (-(B*⟪w,h⟫))) • h

omit [DecidableEq ι] in
lemma helper_floor (y : ι → E) (h : E) (d : ι → ℝ) (N B : ℝ) (hN : 0 ≤ N) {b : ℝ}
    (hb : 0 ≤ b) (hd : ∀ i, |d i| ≤ b) (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0)
    {M D V : ℝ} (t : ℕ) (hs : (∑ i, |⟪path y h N B 0,y i⟫|) ≤ D)
    (ht : (∑ i, |⟪path y h N B t,y i⟫|) ≤ M) (hv : V+b*(M+D) ≤ ⟪path y h N B 0,h⟫) :
    V ≤ ⟪path y h N B t,h⟫ := by
  have hh := invariant y h d (path y h N B)
    (fun t i => Real.sigmoid (-(B*⟪path y h N B t,y i⟫)))
    (fun t => N*Real.sigmoid (-(B*⟪path y h N B t,h⟫)))
    (fun _ => mul_nonneg hN (Real.sigmoid_nonneg _)) (fun _ => rfl) ho t
  have ht' (i : ι) : -(b*(|⟪path y h N B t,y i⟫|+|⟪path y h N B 0,y i⟫|)) ≤
      d i*(⟪path y h N B t,y i⟫-⟪path y h N B 0,y i⟫) := by
    apply (neg_le_neg _).trans (neg_abs_le _)
    rw [abs_mul]
    exact mul_le_mul (hd i) (abs_sub _ _) (abs_nonneg _) hb
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht' i
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  nlinarith [mul_le_mul_of_nonneg_left ht hb,mul_le_mul_of_nonneg_left hs hb]

lemma follows {a B δ V M D E' H N b : ℝ} (y : ι → E) (h : E) (d : ι → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 ≤ B)
    (hN : 0 ≤ N) (hb : 0 ≤ b) (hd : ∀ i, |d i| ≤ b) (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0)
    (hG : ∀ j i, ⟪y j,y i⟫=column a j i) (hcross : ∀ i, |N*⟪h,y i⟫| ≤ 1)
    {l : List ι} {u w : ι → ℝ} (ht : trace a B δ E' l u w)
    (hw : ∀ i, ⟪path y h N B 0,y i⟫=w i) (hw' : (∑ j, |w j|) ≤ D)
    (hv : V+b*(M+D) ≤ ⟪path y h N B 0,h⟫) (hH : Real.exp (-(B*V)) ≤ H)
    (e : ℕ → ℝ) (e0 : 0 ≤ e 0)
    (es : ∀ j < l.length, H+(1+(Fintype.card ι : ℝ)*B)*e j+E' ≤ e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card ι : ℝ)*e j ≤ M) :
    ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*⟪path y h N B j,y i⟫)) := by
  let Ψ := fun j i => ⟪path y h N B j,y i⟫
  have hpert (t : ℕ) (_ : t < l.length) (hM : (∑ j, |Ψ t j|) ≤ M) (i : ι) :
      |Ψ (t+1) i-scoreStep a B (Ψ t) i| ≤ H := by
    have hh := helper_floor y h d N B hN hb hd ho t (by simpa only [hw] using hw') hM hv
    have hsig : Real.sigmoid (-(B*⟪path y h N B t,h⟫)) ≤ H :=
      (sigmoid_neg_le_exp _).trans ((Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hh hB))).trans hH)
    change |⟪path y h N B (t+1),y i⟫-scoreStep a B (Ψ t) i| ≤ _
    rw [path]
    simp only [inner_add_left,sum_inner,real_inner_smul_left,hG,scoreStep,Ψ,add_sub_cancel_left]
    rw [show N*Real.sigmoid (-(B*⟪path y h N B t,h⟫))*⟪h,y i⟫ =
      Real.sigmoid (-(B*⟪path y h N B t,h⟫))*(N*⟪h,y i⟫) by ring,
      abs_mul,abs_of_nonneg (Real.sigmoid_nonneg _)]
    simpa using mul_le_mul hsig (hcross i) (abs_nonneg _) ((Real.sigmoid_nonneg _).trans hsig)
  exact (shadow (d := 0) ha ha' hs hB ht Ψ (fun i => by simp [Ψ,hw]) hpert e e0 es hroom).2

end Path

section Data

variable {p : Params} {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def normalized (index : (ι ⊕ κ) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (i : Fin p.n) : Point p := Sum.elim y (fun _ => h) (index.symm i)

noncomputable def data (index : (ι ⊕ κ) ≃ Fin p.n) (y : ι → Point p) (h : Point p) (R : ℝ) :
    Data p := ⟨fun i => R • normalized index y h i,fun _ => true⟩

omit [Fintype ι] [Fintype κ] in
lemma signed_row (index : (ι ⊕ κ) ≃ Fin p.n) (y : ι → Point p) (h : Point p) (R : ℝ)
    (i : Fin p.n) : signed (data index y h R) i = R • normalized index y h i := by
  simp [data,signed]

lemma sum_rows (index : (ι ⊕ κ) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (f : Point p → Point p) :
    ∑ i,f (normalized index y h i) = (∑ j,f (y j))+(Fintype.card κ : ℝ) • f h := by
  rw [← index.sum_comp (fun i => f (normalized index y h i))]
  simp [normalized,Fintype.sum_sum_type,Nat.cast_smul_eq_nsmul]

omit [Fintype ι] [Fintype κ] in
lemma exact_radius (index : (ι ⊕ κ) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (R : ℝ) (hR : 0 ≤ R) (hh : ‖h‖ ≤ 1) (hy : ∀ j, ‖y j‖=1) (j : ι) :
    radius (data index y h R)=R := by
  refine radius_of_witness _ ?_ (index (Sum.inl j)) ?_
  · intro i
    obtain ⟨k,rfl⟩ := index.surjective i
    cases k with
    | inl i => simp [data,normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,hy]
    | inr k => simpa [data,normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
        using (mul_le_mul_of_nonneg_left hh hR)
  · simp [data,normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,hy]

lemma exact_margin (index : (ι ⊕ κ) ≃ Fin p.n) (u : Point p) (v : ι → Point p) (t : ι → ℝ)
    (R g : ℝ) (hR : 0 ≤ R) (hg : 0 ≤ g) (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (ht : ∀ i,0 ≤ t i)
    (hκ : 0 < Fintype.card κ) :
    margin (data index (fun i => g • u+v i) (make u v t g) R) = R*g := by
  let y := fun i => g • u+v i
  let h := make u v t g
  let D := data index y h R
  let c := (1+∑ i,t i)⁻¹
  let N := (Fintype.card κ : ℝ)
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast hκ.ne'
  let q : ι ⊕ κ → ℝ := Sum.elim (fun i => c*t i) (fun _ => c/N)
  obtain ⟨hc,hq,hb⟩ := helper_bary u v t g ht
  have hh : ⟪u,h⟫=g := by simp [h,make,inner_sub_right,inner_sum,real_inner_smul_right,hu,ho]
  apply margin_of_barycenter D u index q (mul_nonneg hR hg) hu
  · intro i
    obtain ⟨j,rfl⟩ := index.surjective i
    rw [show signed D (index j) = _ from signed_row index y h R (index j),real_inner_smul_right]
    cases j with
    | inl j => simp [normalized,y,inner_add_right,real_inner_smul_right,hu,ho]
    | inr j => simp [normalized,hh]
  · intro i
    cases i with
    | inl i => exact mul_nonneg hc.le (ht i)
    | inr i => exact div_nonneg hc.le (Nat.cast_nonneg _)
  · have hcn : (Fintype.card κ : ℝ)*(c/N) = c := by dsimp [N]; field_simp
    simpa [q,c,Fintype.sum_sum_type,hcn] using hq
  · change (∑ i,q i • signed (data index y h R) (index i))=(R*g) • u
    simp only [signed_row,normalized,Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    simp only [q,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ]
    have hcopies : (Fintype.card κ) • ((c/N) • R • h) = R • (c • h) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,smul_smul]
      congr 1; dsimp [N]; field_simp
    rw [hcopies]
    calc
      _ = R • ((∑ j,(c*t j) • y j)+c • h) := by simp [smul_add,Finset.smul_sum,smul_smul,mul_comm]
      _ = _ := by rw [show (∑ j,(c*t j) • y j)+c • h = g • u from hb,smul_smul]

lemma normalized_path (index : (ι ⊕ κ) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (B : ℝ) (t : ℕ) :
    point (normalized index y h) B (t+1) = path y h (Fintype.card κ : ℝ) B t := by
  induction t with
  | zero =>
    simp only [point,path,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add]
    rw [sum_rows index y h (fun z => (2:ℝ)⁻¹ • z)]
    simp [smul_add,Finset.smul_sum,smul_smul,mul_comm]
  | succ t ih =>
    change point _ _ (t+1)+(∑ i,Real.sigmoid (-(B*⟪point _ _ (t+1),normalized index y h i⟫)) •
      normalized index y h i) = _
    rw [ih,sum_rows index y h
      (fun z => Real.sigmoid (-(B*⟪path y h (Fintype.card κ : ℝ) B t,z⟫)) • z)]
    simp only [path,add_assoc,smul_smul]

omit [Fintype ι] [Fintype κ] in
lemma sigmoid_le_loss (s : ℝ) : Real.sigmoid (-s) ≤ Real.log (1+Real.exp (-s)) := by
  have h : 0 < 1+Real.exp (-s) := by positivity
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hh
  have he : Real.sigmoid (-s) = 1-(1+Real.exp (-s))⁻¹ := by
    rw [Real.sigmoid_neg,Real.sigmoid_def]
  linarith

omit [Fintype ι] [Fintype κ] in
lemma row_loss (D : Data p) (w : Point p) (i : Fin p.n) :
    Real.sigmoid (-⟪w,signed D i⟫)/(p.n : ℝ) ≤ loss D w := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sigmoid_le_loss _).trans
  exact Finset.single_le_sum (f := fun j => Real.log (1+Real.exp (-⟪w,signed D j⟫)))
    (fun j _ => Real.log_nonneg (by linarith [Real.exp_pos (-⟪w,signed D j⟫)]))
    (Finset.mem_univ i)

end Data

end LongTails.Proofs.SeparableLogisticCopiedData
