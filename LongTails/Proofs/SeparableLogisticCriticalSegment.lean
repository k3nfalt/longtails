import LongTails.Proofs.SeparableLogisticCornerGeometry

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticCornerGeometry

namespace LongTails.Proofs.SeparableLogisticCriticalSegment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma gap {A D Z ρ δ : ℝ} (ha : 9/20≤A) (ha' : A≤51/100) (hρ : 0≤ρ)
    (hδ : 0≤δ) (hxy : 2*A≤1-ρ) (hbad : Z≤D+2*δ)
    (hseg : 4*(A+Z+D)≤33*(A*Z-D^2/4)) : 2*ρ-32*δ≤2*A-3*D/2 := by
  have hsub := mul_le_mul_of_nonneg_left hbad (show 0≤33*A-4 by linarith)
  have hphi : -(26*δ)≤(33*A-8)*D-33*D^2/4-4*A := by
    nlinarith only [hseg,hsub,mul_le_mul_of_nonneg_right ha' hδ,hδ]
  have htan : (44/3)*A*(1-2*A)-26*δ≤(8-11*A)*(4*A/3-D) := by
    nlinarith only [hphi,sq_nonneg (D-4*A/3)]
  have hcurv := mul_le_mul_of_nonneg_left hxy (show 0≤A by linarith)
  have hlow : 6*ρ-26*δ≤(8-11*A)*(4*A/3-D) := by
    nlinarith only [htan,hcurv,mul_le_mul_of_nonneg_right ha hρ,hρ]
  apply (mul_le_mul_iff_right₀ (show 0<8-11*A by linarith)).mp
  nlinarith only [hlow,mul_le_mul_of_nonneg_right ha hρ,mul_le_mul_of_nonneg_right ha' hδ,hρ,hδ]

end LongTails.Proofs.SeparableLogisticCriticalSegment
