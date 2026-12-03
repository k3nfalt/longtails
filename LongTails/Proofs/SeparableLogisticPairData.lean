import LongTails.Proofs.SeparableLogisticPairHelper
import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticRepeatedExecution
import LongTails.Proofs.SeparableLogisticPairShadow

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairCalibration
open LongTails.Proofs.SeparableLogisticPairHelper
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticPairShadow
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairData

abbrev Group := Site ⊕ Bool

abbrev params (R γ ε : ℝ) : Params := ⟨10,ε,γ,R⟩
noncomputable def index : Group ≃ Fin 10 := Fintype.equivOfCardEq (by decide)

noncomputable def row (g : ℝ) (P : Site → ℝ) : Group → Space :=
  Sum.elim (active g) (fun b => if b then anchor g else helper g P)

noncomputable def G (g : ℝ) (P : Site → ℝ) (j i : Group) : ℝ := ⟪row g P j,row g P i⟫

noncomputable def data (R γ ε g : ℝ) (P : Site → ℝ) : Data (params R γ ε) :=
  ⟨fun i => R • row g P (index.symm i),fun _ => true⟩

lemma signed_at (R γ ε g : ℝ) (P : Site → ℝ) (i : Fin 10) :
    signed (data R γ ε g P) i=R • row g P (index.symm i) := by simp [data,signed]; rfl

lemma properties {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) (P : Site → ℝ)
    (hp : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2) (i : Group) :
    ‖row g P i‖ ≤ 1 ∧ g ≤ ⟪separator,row g P i⟫ := by
  obtain ⟨hH,hs,_⟩ := estimates hg hg' P hp hP
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  cases i with
  | inl j => exact ⟨(active_norm (by nlinarith) j).le,(sep_active g j).ge⟩
  | inr b =>
    cases b
    · exact ⟨hH,hs⟩
    · simp [row,anchor,norm_smul,sep_unit,abs_of_pos hg,real_inner_smul_right]
      linarith

noncomputable def realInstance {R γ ε g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) (hR : 0 < R) (hγ : R*g=γ)
    (P : Site → ℝ) (hp : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2) : Instance (params R γ ε) := by
  let D := data R γ ε g P
  have hs := properties hg hg' P hp hP
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  refine ⟨D,?_,?_⟩
  · change margin D=γ
    apply Eq.trans _ hγ
    apply margin_of_barycenter D separator (fun _ : Unit => index (.inr true)) (fun _ => 1) (mul_nonneg hR.le hg.le) sep_unit
    · intro i; change _ ≤ ⟪separator,R • row g P (index.symm i)⟫
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hs _).2 hR.le
    · simp
    · simp
    · simp [D,signed_at,row,anchor,smul_smul]; try exact one_smul ℝ _
  · refine radius_of_witness D ?_ (index (.inl (0,false))) ?_
    · intro i; change ‖R • row g P (index.symm i)‖ ≤ R
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
      simpa using mul_le_mul_of_nonneg_left (hs _).1 hR.le
    · change R ≤ ‖R • row g P (index.symm (index (.inl (0,false))))‖
      simp [row,norm_smul,abs_of_pos hR,active_norm (by nlinarith : 0 ≤ 1-19*g^2)]

noncomputable def first (g : ℝ) (P : Site → ℝ) (i : Group) : ℝ := (∑ j,G g P j i)/2

lemma first_active {g : ℝ} (hg : 0 < g) (hg' : 0 < 1-19*g^2) (P : Site → ℝ) (j : Site) :
    first g P (.inl j)=P j := by
  simp only [first,Fintype.sum_sum_type,Fintype.sum_bool,G,row,Sum.elim_inl,Sum.elim_inr,ite_true,ite_false,Bool.false_eq_true]
  have h₁ := active_sum hg'.le j
  rw [sum_inner] at h₁
  simp only [h₁,anchor,real_inner_smul_left,sep_active,calibrated hg hg']
  ring

lemma first_anchor {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) (P : Site → ℝ)
    (hp : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2) : g^2/2 ≤ first g P (.inr true) := by
  have hs := properties hg hg' P hp hP
  have h (j : Group) : g^2 ≤ G g P j (.inr true) := by
    change _ ≤ ⟪row g P j, g • separator⟫
    rw [real_inner_smul_right,real_inner_comm]
    nlinarith [mul_le_mul_of_nonneg_left (hs j).2 hg.le]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  norm_num [Fintype.card_sum,Fintype.card_prod] at hsum
  simp only [first,Fintype.sum_sum_type,Fintype.sum_bool]; linarith [sq_nonneg g]

lemma first_helper {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) (P : Site → ℝ)
    (hp : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2) : 1/16 ≤ first g P (.inr false) := by
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  obtain ⟨_,hs,hlen⟩ := estimates hg hg' P hp hP
  have hd (j : Site) : -(33*g^2) ≤ G g P (.inl j) (.inr false) := by
    change _ ≤ ⟪active g j,helper g P⟫
    rw [real_inner_comm,calibrated hg (by nlinarith)]
    linarith [hp j]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd j)
  norm_num [Fintype.card_prod] at hsum
  have ha : 0 ≤ G g P (.inr true) (.inr false) := by
    change _ ≤ ⟪g • separator,helper g P⟫
    rw [real_inner_smul_left]; exact mul_nonneg hg.le (hg.le.trans hs)
  have hh : G g P (.inr false) (.inr false)=‖helper g P‖^2 := real_inner_self_eq_norm_sq _
  simp only [first,Fintype.sum_sum_type,Fintype.sum_bool,hh]
  linarith

noncomputable def scores (g B : ℝ) (P : Site → ℝ) (t : ℕ) (i : Group) : ℝ :=
  ⟪point (fun i => row g P (index.symm i)) B (t+1),row g P i⟫

lemma init_scores (g B : ℝ) (P : Site → ℝ) : scores g B P 0=first g P := by
  funext i
  simp only [scores,point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,first,sum_inner,real_inner_smul_left]
  rw [← index.sum_comp (fun j => (2:ℝ)⁻¹*⟪row g P (index.symm j),row g P i⟫)]
  simp only [Equiv.symm_apply_apply,G,← Finset.mul_sum]; ring

lemma scores_step (g B : ℝ) (P : Site → ℝ) (t : ℕ) :
    scores g B P (t+1)=update (G g P) B (scores g B P t) := by
  funext i
  change ⟪point _ B ((t+1)+1),_⟫=_
  rw [point,inner_add_left,sum_inner]
  simp only [real_inner_smul_left]
  rw [← index.sum_comp (fun j => Real.sigmoid (-(B*⟪point (fun i => row g P (index.symm i)) B (t+1),row g P (index.symm j)⟫))*⟪row g P (index.symm j),row g P i⟫)]
  simp [update,scores,G]

end LongTails.Proofs.SeparableLogisticPairData
