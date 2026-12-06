import LongTails.Proofs.SeparableLogisticNestedPair.HiddenTransitions

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open ExpandedClock SeparableLogisticPivotClock
noncomputable section
variable {K P J:ℕ}

def edge (J b:ℕ) (k:Fin K) (i:ℕ) := offset b (pairs P J) k + (2*P-i)*stride J
def sweepTime (b:ℕ) (k:Fin K) (s:Fin (2*P)) (j:ℕ) :=
  edge (P:=P) J b k (s.val+1)+(2*J-2*j)

private lemma address (b:ℕ) (k:Fin K) (s:Fin (2*P)) (u:Fin (stride J)) :
    (date b k s u).val=edge (P:=P) J b k (s.val+1)+(2*J-u.val) := by
  have rev:2*P-(s.val+1)+s.val+1=2*P:=by have:=s.isLt;omega
  have e:=congrArg (fun t:ℕ=>t*stride J) rev
  simp only [Nat.add_mul,Nat.one_mul] at e
  have small:=u.isLt
  change offset _ _ _+(2*pairs P J-1-(s.val*stride J+u.val))=_
  rw [show 2*pairs P J=2*P*stride J by simp [pairs,Nat.mul_assoc]]
  dsimp only [edge];unfold stride at *;omega

lemma sweepDates (b:ℕ) (k:Fin K) (s:Fin (2*P)) (j:Fin J):
    let a:=(date b k s (microSlot j false)).val
    let c:=(date b k s (microSlot j true)).val
    a=sweepTime (J:=J) b k s (j.val+1) ∧ a+1=c ∧ c+1=sweepTime (J:=J) b k s j.val:=by
  dsimp only
  simp only [address,sweepTime,microSlot,Bool.false_eq_true,ite_false,ite_true]
  have := j.isLt
  omega

lemma gateEdges (b:ℕ) (k:Fin K) (s:Fin (2*P)):
    let a:=(date b k s (zeroSlot J)).val
    a=sweepTime (J:=J) b k s 0 ∧ a+1=edge (P:=P) J b k s.val := by
  dsimp only
  rw [address]
  have bnd:=s.isLt
  have e:2*P-s.val=(2*P-(s.val+1))+1:=by omega
  refine ⟨by simp [sweepTime,zeroSlot],?_⟩
  dsimp only [edge,zeroSlot]
  rw [e,Nat.add_mul,Nat.one_mul]
  dsimp only [stride]
  omega

private lemma trackNext (w:Model K P J) (k:Fin K) (s:Fin (2*P)) (j:ℕ):
    w.track k s (j+1)=back w.q (w.track k s j) ((w.block k s).left j) ((w.block k s).right j):=rfl

private lemma microForward (w:Model K P J) (k:Fin K) (s:Fin (2*P)) (j:Fin J):
    fireMinus w.q (w.weight (.aux k s j false)) (w.track k s (j.val+1))=w.macroChart k s j true ∧
    firePlus w.q (w.weight (.aux k s j true)) (w.macroChart k s j true)=w.track k s j:=by
  obtain ⟨_,_,a,b,c,d⟩:=pair_forward w.q (w.track k s j) ((w.block k s).left j) ((w.block k s).right j)
  rw [trackNext]
  change Scores.mk _ _=Scores.mk _ _ ∧ Scores.mk _ _=_
  constructor
  · exact congrArg₂ Scores.mk a b
  · exact congrArg₂ Scores.mk c d

lemma sweepRun (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (s:Fin (2*P))
    (start:w.atTime N b (edge (P:=P) J b k (s.val+1))=w.after (blockNo k s+1)) :
    (∀j≤J,w.atTime N b (sweepTime (J:=J) b k s j)=w.track k s j) ∧
    (∀j:Fin J,∀p:Bool,w.atTime N b (date b k s (microSlot j p))=w.macroChart k s j p) ∧
    w.atTime N b (date b k s (zeroSlot J))=w.coreChart k (.pair (rankRow s) (rankFirst s)) ∧
    w.atTime N b (edge (P:=P) J b k s.val)=entered w.b (w.block k s) (w.after (blockNo k s)) := by
  have begin':w.atTime N b (sweepTime (J:=J) b k s J)=w.track k s J:=by
    rw [sweepTime,Nat.sub_self,Nat.add_zero,start]
    exact block_chain ..
  have states(j:ℕ)(hj:j≤J):w.atTime N b (sweepTime (J:=J) b k s j)=w.track k s j:=by
    refine Nat.decreasingInduction (motive:=fun j _ => w.atTime N b (sweepTime (J:=J) b k s j)=w.track k s j) ?_ begin' hj
    intro i hi h
    let z:Fin J:=⟨i,hi⟩
    have dates:=sweepDates b k s z
    have m:=stepMicro w N b k s z false
    have p:=stepMicro w N b k s z true
    rw [←dates.2.2,p,←dates.2.1,m,dates.1,h]
    change firePlus w.q _ (fireMinus w.q _ (w.track k s (z.val+1)))=w.track k s z
    rw [(microForward w k s z).1,(microForward w k s z).2]
  have pivot:=gateEdges (J:=J) b k s
  refine ⟨states,?_,?_,?_⟩
  · intro j p
    have dates:=sweepDates b k s j
    cases p with
    | false =>
      rw [dates.1,states _ (by have:=j.isLt;omega),trackNext]
      rfl
    | true =>
      rw [←dates.2.1,stepMicro,dates.1,states _ (by have:=j.isLt;omega)]
      exact (microForward w k s j).1
  · rw [pivot.1,states _ (Nat.zero_le _)]
    simp only [coreChart,unrank]
  · rw [←pivot.2,stepRegular,pivot.1,states _ (Nat.zero_le _)]
    change shift (-(w.b*(w.block k s).dose)) (shift (w.b*(w.block k s).dose) _) = _
    cases entered w.b (w.block k s) (w.after (blockNo k s))
    simp [shift]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model
