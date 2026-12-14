import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticComparator
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalGeometry

noncomputable def row {p : Params} (D : Data p) (i : Fin p.n) := p.R⁻¹ • signed D i

lemma row_norm {p : Params} (D : Instance p) (hR : 0 < p.R) (i : Fin p.n) :
    ‖row D.val i‖ ≤ 1 := by
  rw [row,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have h := mul_le_mul_of_nonneg_left ((norm_signed_le D.val i).trans_eq D.property.2) (inv_pos.mpr hR).le
  simpa [hR.ne'] using h

end LongTails.Proofs.SeparableLogisticCriticalGeometry
