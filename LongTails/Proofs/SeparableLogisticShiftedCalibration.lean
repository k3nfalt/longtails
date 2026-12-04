import LongTails.Proofs.SeparableLogisticShiftedShooting

namespace LongTails.Proofs.SeparableLogisticShiftedCalibration

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticShiftedShape SeparableLogisticShiftedStages
open SeparableLogisticMixedPivots SeparableLogisticShiftedOutput SeparableLogisticShiftedShooting
open SeparableLogisticBoxInverse

open SeparableLogisticMixedStages (Timing orbit)
open SeparableLogisticShiftedScale (frame base)

def gateLog {P : ℕ} (l : Tape) : Gate P → ℝ
  | .third => l.pivot₃
  | .initial => l.pivot₁
  | .pair i fst => if fst then l.pair₁ i else l.pair₂ i

lemma inverse {B q : ℝ} (bp : 0<B) (qp : q∈Set.Ioo (0:ℝ) 1) :
    Real.sigmoid (-(B*(odds q/B)))=q := by
  rw [show B*(odds q/B)=odds q by field_simp,Real.sigmoid_def,neg_neg,odds,
    Real.exp_log (div_pos (sub_pos.mpr qp.2) qp.1)]
  rw [show 1+(1-q)/q=1/q by field_simp [qp.1.ne']; ring]
  simp

end LongTails.Proofs.SeparableLogisticShiftedCalibration
