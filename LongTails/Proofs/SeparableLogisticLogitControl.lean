import LongTails.Proofs.SeparableLogisticRelativePivots
import LongTails.Proofs.SeparableLogisticShiftedOutput

namespace LongTails.Proofs.SeparableLogisticLogitControl

open SeparableLogisticMixedEpoch SeparableLogisticMixedStages SeparableLogisticMixedGates
open SeparableLogisticMixedPivots SeparableLogisticMixedLogits SeparableLogisticRelativePivots
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedStages SeparableLogisticShiftedPropagation SeparableLogisticShiftedOutput

lemma size {δ r v τ B : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K) (bp : 0<B)
    (w : Trace K P) (Q : w.inside τ) (j : Fin K) (G : Gate P) :
    |w.nextLogit δ r v B j G|≤ -Real.log (lower δ P)/B := by
  obtain ⟨hb,hk,hA,hω⟩ := Q
  have C := (S.bounds hb hk).1
  have Q' := (invariants S T hb hk hA w.inputs hω j j.isLt.le).2
  have A := range T C Q' (hω j) G
  have mp : 0<lower δ P := by dsimp only [lower];positivity [S.pos,show 0<1-δ by linarith only [S.tiny]]
  have mt : lower δ P≤1/8 := by dsimp only [lower];nlinarith only [mul_le_mul_of_nonneg_right T.tail S.pos.le,S.tiny]
  have h := odds_bound mp ⟨A.1,A.2.trans (by linarith only [mt])⟩
  dsimp only [Trace.nextLogit];rw [abs_div,abs_of_pos bp]
  exact div_le_div_of_nonneg_right h bp.le

lemma variation {δ r v τ B D : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (bp : 0<B) (w u : Trace K P) (Q : w.inside τ) (U : u.inside τ)
    (dp : 0≤D) (delta : w.close u τ D) (j : Fin K) (G : Gate P) :
    |w.nextLogit δ r v B j G-u.nextLogit δ r v B j G|≤2048*D/B := by
  obtain ⟨hb,hk,hA,hω⟩ := Q
  obtain ⟨bb,kk,AA,vω⟩ := U
  obtain ⟨db,dk,da,dω⟩ := delta
  have C := (S.bounds hb hk).1
  have C' := (S.bounds bb kk).1
  have q := (invariants S T hb hk hA w.inputs hω j j.isLt.le).2
  have q' := (invariants S T bb kk AA u.inputs vω j j.isLt.le).2
  obtain ⟨_,dy,dx,dh⟩ := sensitivity S T hb hk hA bb kk AA w.inputs u.inputs hω vω dp db dk da dω j j.isLt.le
  have rel := relative T C C' dp (S.lip hb hk bb kk dp db dk) q q' (hω j) (vω j) (dω j) dx dy dh G
  obtain ⟨zp,r₁⟩ := local_range T C q (hω j) G
  have r₂ := (local_range T C' q' (vω j) G).2
  have o := symmetric_lip zp r₁ r₂
  dsimp only [Trace.nextLogit];rw [←sub_div,abs_div,abs_of_pos bp]
  apply div_le_div_of_nonneg_right _ bp.le
  apply (o.trans (mul_le_mul_of_nonneg_left rel (by positivity))).trans
  apply le_of_eq
  field_simp;ring

end LongTails.Proofs.SeparableLogisticLogitControl
