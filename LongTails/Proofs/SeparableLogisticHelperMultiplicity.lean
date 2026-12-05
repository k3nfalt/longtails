import LongTails.Proofs.SeparableLogisticHelper

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHelperMultiplicity

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma coefficients {a s g : ℝ} (p : Fin r → ℝ) (ha : 0 ≤ a)
    (hs : s=1-((r : ℝ)-1)*a) (hgap : 0<s-r*g^2) (hp : ∀ i, 0≤p i) :
    ∃ t : Fin r → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ j,t j)=(∑ j,p j)/(s-r*g^2) ∧
      ∀ i, (1+a)*t i-(a+g^2)*(∑ j,t j)=p i := by
  let q := (∑ j,p j)/(s-r*g^2)
  let t := fun i => (p i+(a+g^2)*q)/(1+a)
  have hadd : 0 < 1+a := by linarith
  have hq : 0 ≤ q := div_nonneg (Finset.sum_nonneg (fun j _ => hp j)) hgap.le
  have hprod : q*(s-r*g^2)=∑ j,p j := div_mul_cancel₀ _ hgap.ne'
  have he : (∑ j,t j)=q := by
    simp only [t,← Finset.sum_div, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    apply (div_eq_iff hadd.ne').mpr
    rw [← hprod,hs]
    ring
  refine ⟨t,fun i => div_nonneg (add_nonneg (hp i) (mul_nonneg (by positivity) hq)) hadd.le,he,?_⟩
  intro i
  rw [he]
  dsimp only [t]
  field_simp
  ring

lemma realize {a s g m : ℝ} (u : E) (v : Fin r → E) (z : Fin r → ℝ)
    (ha : 0 ≤ a) (hm : 0 < m) (hs : s=1-((r : ℝ)-1)*a)
    (hgap : 0 < s-r*g^2) (hz : ∀ i, 0 ≤ z i ∧ 2*z i ≤ s)
    (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2) :
    ∃ t : Fin r → ℝ, (∀ i,0≤t i) ∧
      (∀ i, ⟪make u v t g,g • u+v i⟫=(2*z i-s)/m) ∧
      ‖make u v t g‖^2 ≤ g^2+r*(g^2+s/m)^2/(s-r*g^2) := by
  let p := fun i => g^2-(2*z i-s)/m
  have hp (i) : 0≤p i := by
    dsimp [p]
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz i).2) hm.le,sq_nonneg g]
  obtain ⟨t,ht,hsum,he⟩ := coefficients p ha hs hgap hp
  let h := make u v t g
  have hc (i) : ⟪h,g • u+v i⟫=(2*z i-s)/m := by
    rw [show h=make u v t g from rfl,helper_cross a g u v t hu ho hv]
    have hi := he i
    dsimp only [p] at hi
    linarith
  refine ⟨t,ht,hc,?_⟩
  have hax : ⟪u,h⟫=g := by simp [h,make,inner_sub_right,real_inner_smul_right,inner_sum,ho,hu]
  have hcv (i) : ⟪v i,h⟫ = -p i := by
    have hi := hc i
    rw [real_inner_comm,inner_add_left,real_inner_smul_left,hax] at hi
    dsimp only [p]
    nlinarith only [hi]
  have hn : ‖h‖^2=g^2+∑ j,t j*p j := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold h make
    rw [inner_sub_left,real_inner_smul_left,hax,sum_inner]
    simp only [real_inner_smul_left,hcv,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add,pow_two]
  let U := g^2+s/m
  have hU : 0 ≤ U := by
    have hsn : 0≤s := by linarith [show 0 ≤ (r : ℝ)*g^2 by positivity]
    exact add_nonneg (sq_nonneg _) (div_nonneg hsn hm.le)
  have hpi (i) : p i ≤ U := by
    dsimp only [p,U]
    rw [sub_div]
    linarith [div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (hz i).1) hm.le]
  have hpsum : ∑ j,p j ≤ r*U := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpi j)
  have hprod : ∑ j,t j*p j ≤ ((r : ℝ)*U/(s-r*g^2))*U := by
    calc
      _ ≤ ∑ j,t j*U := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpi j) (ht j)
      _ ≤ _ := by rw [← Finset.sum_mul,hsum]; gcongr
  change ‖h‖^2 ≤ _
  rw [hn]
  apply add_le_add_right
  calc
    _ ≤ _ := hprod
    _ = _ := by dsimp only [U]; ring

lemma unit_radius {r m s g : ℝ} (hm : 0<m) (hs : 0<s-r*g^2)
    (hcap : g^2*(r*m^2+s*m^2+2*r*m*s) ≤ s*(m^2-r*s)) :
    g^2+r*(g^2+s/m)^2/(s-r*g^2) ≤ 1 := by
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hs]
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hm)).mp
  rw [show r*(g^2+s/m)^2*m^2 = r*(g^2*m+s)^2 by field_simp]
  nlinarith only [hcap]

lemma passive_score (u w : E) (v : Fin r → E) (t : Fin r → ℝ) (g L : ℝ)
    (ht : ∀ i,0≤t i) (hax : L ≤ g*⟪w,u⟫) (hactive : ∀ i,⟪w,g • u+v i⟫ ≤ L) :
    L ≤ ⟪w,make u v t g⟫ := by
  have hv (i) : ⟪w,v i⟫ ≤ 0 := by
    have hi := hactive i
    rw [inner_add_right,real_inner_smul_right] at hi
    linarith
  rw [make,inner_sub_right,real_inner_smul_right,inner_sum]
  simp only [real_inner_smul_right]
  linarith [Finset.sum_nonpos (s := Finset.univ) (fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i) (hv i))]

end LongTails.Proofs.SeparableLogisticHelperMultiplicity
