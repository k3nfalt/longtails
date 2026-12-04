import LongTails.Proofs.SeparableLogisticPairCalibration

open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairCalibration
open LongTails.Proofs.SeparableLogisticSimplexFrame
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairHelper

noncomputable def separator : Space := (1/2 : ℝ) • base 0+(Real.sqrt 3/2) • base 1
noncomputable def anchor (g : ℝ) : Space := g • separator

lemma sep_unit : ‖separator‖=1 := by
  have h₁ : ⟪separator,separator⟫=1 := by
    simp only [separator,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,base_inner]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [real_inner_self_eq_norm_sq] at h₁
  nlinarith [norm_nonneg separator]

lemma sep_active (g : ℝ) (j : Site) : ⟪separator,active g j⟫=g := by
  rw [real_inner_comm]
  simp [separator,inner_add_right,real_inner_smul_right,(axis_active g j).1,(axis_active g j).2]

lemma coeff_bound {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) (P : Site → ℝ)
    (hpos : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2) (i : Site) : |coeff g P i| ≤ 2 := by
  have hsum : 0 ≤ ∑ i,P i := Finset.sum_nonneg (fun j _ => hpos j)
  have hp (j : Site) : P j ≤ g^2 := (Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_univ j)).trans hP
  have hm : 0 ≤ mean P ∧ mean P ≤ g^2/8 := by rw [sum_eq] at hsum hP; constructor <;> linarith
  have hpm : 0 ≤ pairMean P i.1 ∧ pairMean P i.1 ≤ g^2 := by
    dsimp only [pairMean]; constructor <;> linarith [hpos (i.1,false),hpos (i.1,true),hp (i.1,false),hp (i.1,true)]
  have hsq : g^2 ≤ (1/128:ℝ)^2 := pow_le_pow_left₀ hg.le hg' 2
  have hA : |common g P| ≤ 33/32 := by
    unfold common; rw [abs_div,abs_of_pos (by positivity : 0 < 32*g^2),div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith [hm.1,hm.2]
  have hB : |offset g P i.1| ≤ 1/20 := by
    unfold offset; rw [abs_div,abs_of_pos (by positivity : 0 < 40*g^2),div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith [hm.1,hm.2,hpm.1,hpm.2,sq_nonneg g]
  have hC : |2*(P i-pairMean P i.1)/(2-38*g^2)| ≤ 1/4 := by
    have hden : 0 < 2-38*g^2 := by linarith
    rw [abs_div,abs_of_pos hden,div_le_iff₀ hden,abs_le]; constructor <;> linarith [hpos i,hp i,hpm.1,hpm.2]
  unfold coeff
  linarith [abs_add_le (common g P) (offset g P i.1),abs_add_le (common g P+offset g P i.1)
    (2*(P i-pairMean P i.1)/(2-38*g^2))]

lemma estimates {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) (P : Site → ℝ)
    (hp : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2) :
    ‖helper g P‖ ≤ 1 ∧ g ≤ ⟪separator,helper g P⟫ ∧ 1/4 ≤ ‖helper g P‖^2 := by
  let V := ∑ i,coeff g P i • active g i
  let e := base (1 : Fin 10)
  have he : ‖e‖=1 := by simp [e,base]
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hgeom : 0 < 1-19*g^2 := by linarith
  have hdot (j : Site) : ⟪V,active g j⟫=2*P j-33*g^2 := by
    have hh := calibrated hg hgeom P j
    have ho := (real_inner_comm (active g j) (base 1)).trans (axis_active g j).2
    simpa [helper,V,inner_add_left,real_inner_smul_left,ho] using hh
  have hlen : ‖V‖ ≤ 24*g := by
    have hpot : ‖V‖^2=(∑ i,coeff g P i*(2*P i-33*g^2)) := by
      calc
        _ = ⟪V,V⟫ := (real_inner_self_eq_norm_sq V).symm
        _ = ⟪V,∑ i,coeff g P i • active g i⟫ := rfl
        _ = _ := by rw [inner_sum]; simp only [real_inner_smul_right,hdot]
    have hterm (i : Site) : coeff g P i*(2*P i-33*g^2) ≤ 66*g^2 := by
      have hi := (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans hP
      have ha : |2*P i-33*g^2| ≤ 33*g^2 := by
        rw [abs_le]; constructor <;> linarith [hp i,sq_nonneg g]
      have hh := mul_le_mul (coeff_bound hg hg' P hp hP i) ha (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at hh
      linarith [(le_abs_self (coeff g P i*(2*P i-33*g^2))).trans hh]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    norm_num [Fintype.card_prod] at hh
    nlinarith [hh,hpot,norm_nonneg V]
  have hperp : ⟪V,e⟫=0 := by
    simp [V,e,sum_inner,real_inner_smul_left,fun j => (axis_active g j).2]
  have hCn : ‖(1/2 : ℝ) • e‖=1/2 := by rw [norm_smul,he]; norm_num
  have hH : helper g P=V+(1/2 : ℝ) • e := rfl
  have hHsq : ‖helper g P‖^2 = ‖V‖^2+1/4 := by
    rw [hH,norm_add_sq_real,hCn,real_inner_smul_right,hperp]; ring
  have hV0 : -‖V‖ ≤ ⟪base 0,V⟫ := by
    have hh := neg_le_of_abs_le (abs_real_inner_le_norm (base (0 : Fin 10)) V)
    simpa [base] using hh
  have hsep : ⟪separator,helper g P⟫=⟪base 0,V⟫/2+Real.sqrt 3/4 := by
    rw [hH]; simp only [separator,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [show ⟪base 1,V⟫=0 from (real_inner_comm _ _).trans hperp]
    dsimp only [e]; rw [base_inner,base_inner]; norm_num; ring
  refine ⟨?_,?_,by linarith [sq_nonneg ‖V‖]⟩
  · have hh := norm_add_le V ((1/2 : ℝ) • e)
    rw [← hH,hCn] at hh; linarith
  · have h₁ : 1 ≤ Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg (3:ℝ)]
    linarith

end LongTails.Proofs.SeparableLogisticPairHelper
