import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
import LongTails.Proofs.SeparableLogisticPlanarShooting
namespace LogisticUniformCollision.HighWarm
open Real Set Param Replay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma first_step (f:Frame) (w:State) (B:ℝ):
    (realStep B f w).first=w.first+weights B f w 0-f.a*weights B f w 1-f.b*weights B f w 2:=by
  let q:=weights B f w
  change (w.add f (q 0) (q 1) (q 2)).first=w.first+q 0-f.a*q 1-f.b*q 2
  dsimp only [State.add,State.first,Frame.a,Frame.b];ring
end LogisticUniformCollision.HighWarm
