import LongTails.Algorithms.LogisticTargetLoss
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Proofs.SeparableLogisticPaddedBounds

open OracleTemplate MeasureTheory
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma hard_exists {p : Params} (hp : spec.valid p) : Nonempty (Hard p) := by
  obtain ⟨hn, _, _, _, hg, hR⟩ := hp
  exact SeparableLogisticPaddedBounds.inhabited p (by omega) hg hR

lemma instance_exists {p : Params} (hp : spec.valid p) : Nonempty (Instance p) :=
  ⟨(hard_exists hp).some.toInstance⟩

end LongTails.Proofs.LogisticTargetLoss
