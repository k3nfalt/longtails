import LongTails.Proofs.SeparableLogisticSimplexParameters
import LongTails.Proofs.SeparableLogisticHelper

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexParameters
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHelperEstimates

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sum_norm_sq {a s g : ℝ} (v : ι → E) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) :
    ‖∑ j,v j‖^2 = (Fintype.card ι : ℝ)*(s-(Fintype.card ι : ℝ)*g^2) := by
  have h (i : ι) : ⟪∑ j,v j,v i⟫=s-(Fintype.card ι : ℝ)*g^2 := by
    rw [sum_inner]
    simp_rw [hv]
    rw [Finset.sum_sub_distrib]
    have hcol := gram_sum a (fun _ : ι => (1 : ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcol ⊢
    nlinarith only [hcol,hs]
  rw [← real_inner_self_eq_norm_sq,inner_sum]
  simp [h]; ring

omit [DecidableEq ι] in
lemma deviations {v : ι → ℝ} {D : ℝ} (hr : 0 < (Fintype.card ι : ℝ))
    (hv : (∑ i, |v i|) ≤ D) : ∑ j, |v j-mean v| ≤ 2*D := by
  have hh := mean_bound hv
  rw [le_div_iff₀ hr] at hh
  calc
    _ ≤ ∑ j, (|v j|+|mean v|) := Finset.sum_le_sum fun j _ => abs_sub _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; linarith

lemma helper_norm {a s g D : ℝ} (u : E) (v : ι → E) (z : ι → ℝ)
    (hg : 0 < g) (hg' : g ≤ 1/8) (hr : 1 ≤ (Fintype.card ι : ℝ))
    (ha : 0 ≤ a) (hs : 0 < s) (hrow : s=1-((Fintype.card ι : ℝ)-1)*a)
    (hsize : (Fintype.card ι : ℝ)*s=1/4)
    (hgeom : (Fintype.card ι : ℝ)*g^2 ≤ s/6)
    (hD : D ≤ ((Fintype.card ι : ℝ)*g^2/s)/4096) (hD' : D ≤ 1/64)
    (hu : ‖u‖=1) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hz : (∑ i, |z i|) ≤ D) : ‖make u v (coefficient a s g z) g‖ ≤ 1 := by
  let q := averageCoefficient s g z
  let d := fun i => 2*(z i-mean z)/(1+a)
  have hr' : 0 < (Fintype.card ι : ℝ) := by linarith
  obtain ⟨hq,hq'⟩ := average_control hr hs hg hsize hgeom hz hD
  change _ ≤ q-1 at hq
  change q ≤ _ at hq'
  have hq₀ : 0 ≤ q := by linarith [show 0 ≤ ((Fintype.card ι : ℝ)*g^2/s)/2 by positivity]
  have hnorm (i : ι) : ‖v i‖ ≤ 1 := by
    have hh := hv i i
    rw [real_inner_self_eq_norm_sq] at hh
    simp only [column,ite_true] at hh
    nlinarith [sq_nonneg g,norm_nonneg (v i)]
  have hsumnorm : ‖∑ i,v i‖ ≤ 1/2 := by
    have hh := sum_norm_sq v hv hrow
    nlinarith [sq_nonneg ((Fintype.card ι : ℝ)*g),norm_nonneg (∑ i,v i)]
  have hd (i : ι) : |d i| ≤ 2*|z i-mean z| := by
    dsimp [d]
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by linarith : 0 < 1+a),
      div_le_iff₀ (by linarith : 0 < 1+a)]
    nlinarith [mul_nonneg (abs_nonneg (z i-mean z)) ha]
  have hdev : ‖∑ i,d i • v i‖ ≤ 4*D := by
    calc
      _ ≤ ∑ i, ‖d i • v i‖ := norm_sum_le _ _
      _ ≤ ∑ i, 2*|z i-mean z| := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        simpa using mul_le_mul (hd i) (hnorm i) (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith [deviations hr' hz]
  have he : make u v (coefficient a s g z) g = g • u-q • (∑ i,v i)+(∑ i,d i • v i) := by
    simp only [make,coefficient,sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,q,d]; abel
  rw [he]
  have hh := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le (g • u) (q • ∑ i, v i)) ‖∑ i,d i • v i‖)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hg,abs_of_nonneg hq₀,hu,mul_one] at hh
  nlinarith only [hh,hdev,hg',hD', mul_le_mul hq' hsumnorm (norm_nonneg _) (by norm_num : 0 ≤ (3/2:ℝ))]

end LongTails.Proofs.SeparableLogisticHelperEstimates
