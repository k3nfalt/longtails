import LongTails.Proofs.SeparableLogisticHelperInvariant
import LongTails.Proofs.SeparableLogisticShadow

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticShadow
open LongTails.Proofs.SeparableLogisticHelperInvariant
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSimplexPath

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def path (y : ι → E) (h : E) (B : ℝ) : ℕ → E
  | 0 => (1/2:ℝ) • ((∑ j,y j)+h)
  | t+1 =>
    let w := path y h B t
    w + (∑ i, Real.sigmoid (-(B*⟪w,y i⟫)) • y i) + Real.sigmoid (-(B*⟪w,h⟫)) • h

omit [DecidableEq ι] in
lemma margin_displacement (y : ι → E) (h : E) (d : ι → ℝ) (B : ℝ)
    (hd : ∀ i, |d i| ≤ 2) (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0)
    {M D V : ℝ} (t : ℕ) (hs : (∑ i, |⟪path y h B 0,y i⟫|) ≤ D)
    (ht : (∑ i, |⟪path y h B t,y i⟫|) ≤ M) (hv : V+2*(M+D) ≤ ⟪path y h B 0,h⟫) :
    V ≤ ⟪path y h B t,h⟫ := by
  have hh := invariant y h d (path y h B) (fun t i => Real.sigmoid (-(B*⟪path y h B t,y i⟫)))
    (fun t => Real.sigmoid (-(B*⟪path y h B t,h⟫))) (fun _ => Real.sigmoid_nonneg _)
    (fun _ => rfl) ho t
  have ht' (i : ι) : -(2*(|⟪path y h B t,y i⟫|+|⟪path y h B 0,y i⟫|)) ≤
      d i*(⟪path y h B t,y i⟫-⟪path y h B 0,y i⟫) := by
    apply (neg_le_neg _).trans (neg_abs_le _)
    rw [abs_mul]
    exact mul_le_mul (hd i) (abs_sub _ _) (abs_nonneg _) (by norm_num)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht' i
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  linarith

lemma follows {a B δ V M D E' H : ℝ} (y : ι → E) (h : E) (d : ι → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 ≤ B)
    (hd : ∀ i, |d i| ≤ 2) (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0)
    (hG : ∀ j i, ⟪y j,y i⟫=column a j i) (hcross : ∀ i, |⟪h,y i⟫| ≤ 1)
    {l : List ι} {u w : ι → ℝ} (ht : trace a B δ E' l u w)
    (hw : ∀ i, ⟪path y h B 0,y i⟫=w i) (hw' : (∑ j, |w j|) ≤ D)
    (hv : V+2*(M+D) ≤ ⟪path y h B 0,h⟫) (hH : Real.exp (-(B*V)) ≤ H)
    (e : ℕ → ℝ) (e0 : 0 ≤ e 0) (es : ∀ j < l.length, H+(1+(Fintype.card ι : ℝ)*B)*e j+E' ≤ e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card ι : ℝ)*e j ≤ M) :
    ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*⟪path y h B j,y i⟫)) := by
  let Ψ := fun j i => ⟪path y h B j,y i⟫
  have hpert (t : ℕ) (_ : t < l.length) (hM : (∑ j, |Ψ t j|) ≤ M) (i : ι) :
      |Ψ (t+1) i-scoreStep a B (Ψ t) i| ≤ H := by
    have hh := margin_displacement y h d B hd ho t (by simpa only [hw] using hw') hM hv
    have hsig : Real.sigmoid (-(B*⟪path y h B t,h⟫)) ≤ H :=
      (sigmoid_neg_le_exp _).trans ((Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hh hB))).trans hH)
    change |⟪path y h B (t+1),y i⟫-scoreStep a B (Ψ t) i| ≤ _
    rw [path]
    simp only [inner_add_left,sum_inner,real_inner_smul_left,hG,scoreStep,Ψ,add_sub_cancel_left]
    rw [abs_mul,abs_of_nonneg (Real.sigmoid_nonneg _)]
    simpa using mul_le_mul hsig (hcross i) (abs_nonneg _) ((Real.sigmoid_nonneg _).trans hsig)
  exact (shadow (d := 0) ha ha' hs hB ht Ψ (fun i => by simp [Ψ,hw]) hpert e e0 es hroom).2

end LongTails.Proofs.SeparableLogisticSimplexPath
