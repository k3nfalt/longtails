import LongTails.Proofs.SeparableLogisticHighMargin.HighPairGeometry
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmIgnite
namespace LogisticUniformCollision.HighPulse
open Replay HighWarm Real Set
def site (a:Bool):Fin 3:=if a then 1 else 0
noncomputable def read (a:Bool) (f:Frame) (w:State):=margin w f (site a)
noncomputable def Q (a:Bool) (B:ℝ) (f:Frame) (w:State):=weights B f w (site a)
lemma response (a:Bool) (B:ℝ) (f:Frame) (w:State):Q a B f w=sigmoid (-(B*read a f w)):=by cases a <;> rfl
lemma feedback (a:Bool) (B:ℝ) (f:Frame) (w:State):
    read (!a) f (realStep B f w)=read (!a) f w-f.a*Q a B f w+Q (!a) B f w+
      (if a then -f.b else f.d)*weights B f w 2:=by
  let x:=weights B f w 0;let y:=weights B f w 1;let z:=weights B f w 2
  cases a
  · change (w.add f x y z).second f=w.second f-f.a*x+y+f.d*z
    dsimp only [State.second,State.add,Frame.d,Frame.a];ring
  · change (w.add f x y z).first=w.first-f.a*y+x+(-f.b)*z
    dsimp only [State.first,State.add,Frame.a,Frame.b];ring
end LogisticUniformCollision.HighPulse
