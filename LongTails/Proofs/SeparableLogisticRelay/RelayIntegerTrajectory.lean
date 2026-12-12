import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerShadow
import LongTails.Proofs.SeparableLogisticRelay.CollisionCalendar
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticRelay.CollisionExecution
namespace LogisticUniformCollision.IntegerSeed
open Real Replay LongTails.Proofs.SeparableLogisticMixedWalk LongTails.Proofs.SeparableLogisticMixedRows
lemma replay (g:Frame) (w:State) (u v z:ℝ) (i:Fin 3):
    margin (w.add g u v z) g i=margin w g i+∑j,amounts u v z j*gram (Param.lift g) j i:=by
  rw [← Physical.compatible,Param.conjugate,scores_add,Physical.compatible]
end LogisticUniformCollision.IntegerSeed
