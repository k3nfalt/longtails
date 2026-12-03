import LongTails.Proofs.SeparableLogisticHelperEstimates

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexParameters
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHelperMargin

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma helper_initial {a s g D : ℝ} (u : E) (v : ι → E) (z : ι → ℝ)
    (hg : 0 < g) (hr : 1 ≤ (Fintype.card ι : ℝ))
    (ha : 0 ≤ a) (hs : 0 < s) (hrow : s=1-((Fintype.card ι : ℝ)-1)*a)
    (hsize : (Fintype.card ι : ℝ)*s=1/4) (hgeom : (Fintype.card ι : ℝ)*g^2 ≤ s/6)
    (hD : D ≤ ((Fintype.card ι : ℝ)*g^2/s)/4096) (hD' : D ≤ s/8)
    (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hz : (∑ i, |z i|) ≤ D) :
    let h := make u v (coefficient a s g z) g
    let w := (1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+h)
    (∀ i, ⟪w,g • u+v i⟫=z i) ∧ (Fintype.card ι : ℝ)*g^2/s/64 ≤ ⟪w,h⟫ := by
  let r := (Fintype.card ι : ℝ)
  let t := coefficient a s g z
  let h := make u v t g
  let level := r*g^2/s
  have hr' : 0 < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hr
  have hden : s-(Fintype.card ι : ℝ)*g^2 ≠ 0 := by linarith
  have hcross (i : ι) : ⟪h,g • u+v i⟫=2*z i-s := by
    exact (helper_cross a g u v t hu ho hv i).trans
      (coefficient_cross hr' hrow hden (by linarith) i)
  have hrows (i : ι) : ⟪∑ j : ι,(g • u+v j),g • u+v i⟫ = s := by
    rw [sum_inner]
    simp_rw [centered_gram a g u v hu ho hv i]
    have hc := gram_sum a (fun _ : ι => (1 : ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
    linarith
  have huh : ⟪h,u⟫=g := by
    rw [real_inner_comm]
    simp [h,make,inner_sub_right,inner_sum,real_inner_smul_right,hu,ho]
  have hnlevel : 0 ≤ level := by dsimp [level,r]; positivity
  have cross (i : ι) : s/2 ≤ -⟪v i,h⟫ := by
    have hh := hcross i
    have hi := (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans hz
    rw [inner_add_right,real_inner_smul_right,huh,real_inner_comm (v i) h] at hh
    nlinarith [le_abs_self (z i),sq_nonneg g]
  have hterm (i : ι) : (level/4)*(s/2) ≤ (1-t i)*⟪v i,h⟫ := by
    have hh := coeff_control hr hs hg ha hsize hgeom hz hD i
    change level/4 ≤ t i-1 at hh
    have hp := mul_le_mul hh (cross i) (by linarith) (by linarith : 0 ≤ t i-1)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  dsimp only
  constructor
  · intro i
    change ⟪(1/2:ℝ) • ((∑ j : ι,(g • u+v j))+h),g • u+v i⟫ = _
    rw [real_inner_smul_left,inner_add_left,hrows,hcross]
    ring
  · change level/64 ≤ ⟪(1/2:ℝ) • ((∑ j : ι,(g • u+v j))+h),h⟫
    rw [real_inner_smul_left,mean_helper_score u v t g hu ho]
    have hh := congrArg (fun x : ℝ => x*level) hsize
    change _ ≤ ∑ i,(1-t i)*⟪v i,make u v t g⟫ at hsum
    nlinarith [mul_nonneg (show (0:ℝ) ≤ Fintype.card ι by positivity) (sq_nonneg g),sq_nonneg g]

end LongTails.Proofs.SeparableLogisticHelperMargin
