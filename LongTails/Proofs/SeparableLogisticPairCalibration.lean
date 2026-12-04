import LongTails.Proofs.SeparableLogisticPairFrame

open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticSimplexFrame
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairCalibration

noncomputable def pairMean (v : Site → ℝ) (j : Fin 4) : ℝ := (v (j,false)+v (j,true))/2
noncomputable def mean (v : Site → ℝ) : ℝ := (∑ j,pairMean v j)/4

lemma sum_eq (v : Site → ℝ) : ∑ i,v i=8*mean v := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mean,pairMean,← Finset.sum_div]
  ring_nf
  simp_rw [add_comm (v (_,true)) (v (_,false))]

lemma group_eq (v : Site → ℝ) (j : Fin 4) :
    (∑ i : Site,if i.1=j then v i else 0)=2*pairMean v j := by
  rw [Fintype.sum_prod_type]
  simp [pairMean,Finset.sum_add_distrib]
  ring

lemma response {g : ℝ} (hg : 0 ≤ 1-19*g^2) (v : Site → ℝ) (j : Site) :
    (∑ i,v i*⟪active g i,active g j⟫)=
      (2-38*g^2)*(v j-pairMean v j.1)+40*g^2*(pairMean v j.1-mean v)+32*g^2*mean v := by
  have hh (i : Site) : v i*⟪active g i,active g j⟫=
      -g^2*v i+(-1+39*g^2)*(if i.1=j.1 then v i else 0)+(2-38*g^2)*(if i=j then v i else 0) := by
    rw [active_gram hg]
    by_cases hi : i=j
    · subst i; simp; ring
    · by_cases h : i.1=j.1 <;> simp [hi,h,cross] <;> ring
  simp_rw [hh]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,group_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_eq_left]
  rw [sum_eq v]
  ring

noncomputable def common (g : ℝ) (P : Site → ℝ) : ℝ := (2*mean P-33*g^2)/(32*g^2)
noncomputable def offset (g : ℝ) (P : Site → ℝ) (j : Fin 4) : ℝ :=
  2*(pairMean P j-mean P)/(40*g^2)
noncomputable def coeff (g : ℝ) (P : Site → ℝ) (i : Site) : ℝ :=
  common g P + offset g P i.1 + 2*(P i-pairMean P i.1)/(2-38*g^2)

lemma coeff_pair (g : ℝ) (P : Site → ℝ) (i : Fin 4) : pairMean (coeff g P) i=common g P+offset g P i := by
  simp only [coeff,pairMean]; ring

lemma coeff_mean (g : ℝ) (P : Site → ℝ) : mean (coeff g P)=common g P := by
  unfold mean
  simp_rw [coeff_pair]
  have ho : ∑ i,offset g P i=0 := by
    simp only [offset,← Finset.sum_div,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mean]
    ring
  rw [Finset.sum_add_distrib,ho]; simp

noncomputable def helper (g : ℝ) (P : Site → ℝ) : Space :=
  (∑ i,coeff g P i • active g i)+(1/2 : ℝ) • base 1

lemma calibrated {g : ℝ} (hg : 0 < g) (hg' : 0 < 1-19*g^2) (P : Site → ℝ) (j : Site) :
    ⟪helper g P,active g j⟫=2*P j-33*g^2 := by
  have ho := (real_inner_comm (active g j) (base 1)).trans (axis_active g j).2
  simp only [helper,inner_add_left,real_inner_smul_left,sum_inner,ho,mul_zero,add_zero,response hg'.le,coeff_pair,coeff_mean]
  have h₀ : 2-38*g^2 ≠ 0 := by linarith
  unfold coeff offset common
  field_simp
  ring

lemma active_sum {g : ℝ} (hg : 0 ≤ 1-19*g^2) (j : Site) : ⟪∑ i,active g i,active g j⟫=32*g^2 := by
  have hh := response hg (fun _ => 1) j
  simpa [sum_inner,pairMean,mean] using hh

end LongTails.Proofs.SeparableLogisticPairCalibration
