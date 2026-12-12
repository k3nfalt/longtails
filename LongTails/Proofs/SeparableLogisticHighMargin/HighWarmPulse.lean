import LongTails.Proofs.SeparableLogisticRelay.AdjustableFour
namespace LogisticUniformCollision.HighWarm
open Replay AdjustableReset Real Set
noncomputable def tilt (f:Frame) (p:State):=p.E+f.δ*p.lam
lemma read_tilt (f:Frame) (p:State) :f.a*tilt f p=p.E-f.δ*p.second f:=by
  dsimp only [tilt,State.second,Frame.a];ring
end LogisticUniformCollision.HighWarm
