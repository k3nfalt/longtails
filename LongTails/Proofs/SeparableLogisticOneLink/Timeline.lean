import LongTails.Proofs.SeparableLogisticOneLink.Dates
import LongTails.Proofs.SeparableLogisticOneLink.Family
import LongTails.Proofs.SeparableLogisticNestedPair.HiddenBlock

open scoped BigOperators
namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical
open OneLinkClock (lift before)
open OneLinkVisits (label oldEnd atOld)
open OneLinkFamily (amount)
open SeparableLogisticPivotClock (tick)
noncomputable section
variable {K P J:ℕ}
def coefficients (w:Model K P J) (N m:ℤ) (b t:ℕ) (i:Fin 5):=∑s∈Finset.range t,amount w (label N m b s i)
def source (w:Model K P J) (N:ℤ) (b u:ℕ) (i:Fin 3):=
  SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source (SeparableLogisticClockAddress.stream N b u i)
def code (b:ℕ) (t:ℕ):=before (lift P J (b+1)) (oldEnd b K P) t

lemma markDose (w:Model K P J) (a:SeparableLogisticNominalScores.Action K P):
    amount w (Mark.ofCore a)=SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source a:=by
  cases a <;> rfl

lemma originalDose (w:Model K P J) (N m:ℤ) (b t:ℕ) (i:Fin 3):
    amount w (label N m b t (i.castLE (by decide)))=
      if code (K:=K) (P:=P) (J:=J) b t<oldEnd b K P ∧ lift P J (b+1) (code (K:=K) (P:=P) (J:=J) b t)=t then
        source w N b (code (K:=K) (P:=P) (J:=J) b t) i else 0:=by
  let u:=code (K:=K) (P:=P) (J:=J) b t
  have lt:(i.castLE (by decide):Fin 5).val<3:=i.isLt
  unfold label atOld
  change amount w (if h':_ then (match (if h:u<oldEnd b K P ∧ lift P J (b+1) u=t then some (tick N b ⟨u,h.1⟩) else none) with
    | some o=>Mark.ofCore (SeparableLogisticPivotActions.read N o ⟨_,h'⟩)
    | none=>.sat false) else _)=_
  rw [dite_eq_left lt]
  change _=(if u<oldEnd b K P ∧ lift P J (b+1) u=t then source w N b u i else 0)
  by_cases active:u<oldEnd b K P ∧ lift P J (b+1) u=t
  · simp only [dite_eq_left active,ite_eq_left active]
    rw [markDose]
    simp [source,SeparableLogisticClockAddress.stream,show u<SeparableLogisticPivotClock.length b K P from active.1,SeparableLogisticPivotActions.word]
  · simp only [dite_eq_right active,ite_eq_right active];rfl

lemma fromDates (w:Model K P J) (N m:ℤ) (b t:ℕ) (jp:0<J) (i:Fin 3):
    coefficients w N m b t (i.castLE (by decide))=
      ∑u∈Finset.range (code (K:=K) (P:=P) (J:=J) b t),source w N b u i:=by
  classical
  let L:=oldEnd b K P
  let f:=lift P J (b+1)
  let us:=(Finset.range L).filter (fun u=>f u<t)
  have H:=OneLinkClock.strict P J (b+1) jp
  have c (u:ℕ) (hu:u<L):code (K:=K) (P:=P) (J:=J) b (f u)=u:=OneLinkClock.compressed f H L u hu.le
  have subset:us.image f⊆Finset.range t:=by intro d hd;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hd;exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
  have off (d:ℕ) (hd:d∈Finset.range t) (missing:d∉us.image f):amount w (label N m b d (i.castLE (by decide)))=0:=by
    rw [originalDose]
    split
    · rename_i h
      exfalso;apply missing
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1,by change lift P J (b+1) _<t;rw [h.2];exact Finset.mem_range.mp hd⟩,h.2⟩
    · rfl
  calc
    _=∑d∈us.image f,amount w (label N m b d (i.castLE (by decide))):=(Finset.sum_subset subset off).symm
    _=∑u∈us,source w N b u i:=by
      rw [Finset.sum_image (by intro x _ y _ h;exact H.injective h)]
      apply Finset.sum_congr rfl;intro u hu
      have lt:=Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      rw [originalDose,c u lt,ite_eq_left ⟨lt,rfl⟩]
    _=_:=OneLinkClock.counts f H L t _

lemma compressed (w:Model K P J) (N m:ℤ) (b t:ℕ) (jp:0<J) (i:Fin 3):
    coefficients w N m b t (i.castLE (by decide))=w.compressedCounts N b (code (K:=K) (P:=P) (J:=J) b t) i:=by
  rw [fromDates w N m b t jp i]
  generalize code (K:=K) (P:=P) (J:=J) b t=z
  induction z with
  | zero=>simp [Model.compressedCounts]
  | succ z ih=>rw [Finset.sum_range_succ,ih];rfl

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open OneLinkClock (lift width stride before)
open SeparableLogisticMixedPivots (Gate)
open ExpandedClock (rank)
variable {K P J:ℕ}
noncomputable section

lemma outPair (N:ℤ) (burn:ℕ) (k:Fin K) (i:Fin P) (j:Fin J) (plus:Bool):
    let t:=auxDate burn k i j plus
    (atOld (K:=K) (P:=P) (J:=J) N burn t=none ∧
      before (lift P J (burn+1)) (oldEnd burn K P) t=leftTick burn k i) ∨
    (∃ old:Fin P,old.val=i.val+1 ∧ atOld (K:=K) (P:=P) (J:=J) N burn t=some (.pair k old false) ∧
      before (lift P J (burn+1)) (oldEnd burn K P) t=leftTick burn k i-1):=by
  intro t
  let u:=leftTick burn k i
  let cell':=cell k i burn J
  let f:=lift P J (burn+1)
  let L:=oldEnd burn K P
  have tj:t=cell'+bit j plus:=by dsimp [t,cell',auxDate,bit,cell];omega
  have small:bit j plus<2*J:=by dsimp only [bit];split <;> omega
  have hi:t<f u:=by change _<lift P J (burn+1) (leftTick burn k i);rw [leftval];dsimp only [cell'] at tj;omega
  have up:0<u:=by dsimp [u,leftTick,SeparableLogisticPivotClock.offset];omega
  have cap:u<L:=leftBound burn k i
  have dp:0<J:=by omega
  have mono:StrictMono f:=OneLinkClock.strict P J (burn+1) dp
  by_cases skip:f (u-1)<t
  · exact Or.inl ⟨old_gap N dp cap up skip hi,before_gap f mono cap up skip hi.le⟩
  · by_cases q:i.val+1<P
    · let a:Fin P:=⟨i.val+1,q⟩
      have h:=prev_inside (J:=J) burn k i q
      have ff:f (u-1)=cell':=h.2
      have eq:t=f (u-1):=by omega
      have atT:t=coreDate J burn k (.pair a false):=by
        rw [eq,show u-1=leftTick burn k a+1 from h.1.symm]
        change f _=f _;dsimp [leftTick,SeparableLogisticPivotClock.slot,SeparableLogisticPivotClock.location];congr 1
      exact Or.inr ⟨a,rfl,atT.symm ▸ oldCore N dp burn k (.pair a false),
        eq.symm ▸ OneLinkClock.compressed f mono L _ (by omega : u-1≤L)⟩
    · have lo:f (u-1)+1=cell':=prev_first burn k i (by have :=i.isLt;omega)
      omega

lemma noneLeft (burn:ℕ) (k:Fin K) (i:Fin P):
    auxAt (K:=K) (P:=P) (J:=J) burn (coreDate J burn k (.pair i true))=none:=by
  rw [(dates _ _ _).1,decode burn k i (2*J) (by dsimp [stride];omega),dite_eq_right (by omega)]

lemma afterPair (burn:ℕ) (k:Fin K) (i:Fin P):
    let t:=coreDate J burn k (.pair i false)
    (i.val=0 ∧ auxAt (K:=K) (P:=P) (J:=J) burn t=none) ∨
    (∀ _jp:0<J,∃a:Fin P,∃g:Fin J,a.val+1=i.val ∧ g.val+1=J ∧
      auxAt (K:=K) (P:=P) (J:=J) burn t=some (k,a,g,false)):=by
  intro t
  have e:t=cell k i burn J+stride J:=(dates _ _ _).2
  by_cases z:i.val=0
  · left;refine ⟨z,?_⟩
    have b:P-1-i.val+1=P:=by omega
    have eq:t=base (P:=P) burn J k+(P*stride J+0):=by
      calc
        t=base (P:=P) burn J k+((P-1-i.val)+1)*stride J:=by rw [e,Nat.add_mul,Nat.one_mul];dsimp only [cell];omega
        _=_:=by rw [b,Nat.add_zero]
    rw [eq]; exact noneTail burn k 0 (by decide)
  · right;intro jp
    let a:Fin P:=⟨i.val-1,by omega⟩
    let g:Fin J:=⟨J-1,by omega⟩
    have eq:t=auxDate burn k a g false:=by
      have da:P-1-a.val=P-1-i.val+1:=by dsimp only [a];omega
      rw [e];simp only [auxDate,cell,da,Nat.add_mul,Nat.one_mul,Bool.false_eq_true,ite_false,Nat.add_zero]
      dsimp only [g];rw [show J-1-(J-1)=0 by omega,Nat.mul_zero,Nat.add_zero];omega
    exact ⟨a,g,by dsimp [a];omega,by dsimp [g];omega,eq.symm ▸ decodeAux burn k a g false⟩

lemma endNoAux (burn:ℕ) (k:Fin K) (d:ℕ) (h:d<3):
    auxAt (K:=K) (P:=P) (J:=J) burn (base (P:=P) burn J k+(P*stride J+1+d))=none:=by
  rw [Nat.add_assoc (P*stride J)];apply noneTail;omega

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkVisits (label atOld auxAt auxDate coreDate)
open OneLinkPhysical (coefficients)
open OneLinkFamily (amount)
open OneLink (packet weight after atInner)
open ExpandedClock (rank)
open Model (firePlus fireMinus)
open SeparableLogisticPivotActions (read)
open SeparableLogisticMixedPivots (Gate)
variable {K P J:ℕ}
noncomputable section

def increments (w:Model K P J) (n:Fin 5→ℝ):Scores:=
  ⟨-w.b*n 0+(w.g+w.h)*n 2+n 3-w.q*n 4,-w.b*n 0+(w.g-w.h)*n 2+n 4-w.q*n 3⟩
def atTime (w:Model K P J) (N m:ℤ) (b t:ℕ):=increments w (coefficients w N m b t)
def add (x y:Scores):Scores:=⟨x.p+y.p,x.m+y.m⟩

lemma step (w:Model K P J) (N m:ℤ) (b t:ℕ):
  atTime w N m b (t+1)=add (atTime w N m b t) (increments w (fun i=>amount w (label N m b t i))):=by
  dsimp only [atTime,increments,coefficients,add];simp only [Finset.sum_range_succ];congr 1 <;> ring

lemma micro (w:Model K P J) (N m:ℤ) (burn:ℕ) (k:Fin K) (i:Fin P) (j:Fin J) (p:Bool):
    let t:=auxDate burn k i j p
    atTime w N m burn (t+1)=(if p then firePlus else fireMinus) w.q
      (weight w (.aux k (rank i true) j p)) (atTime w N m burn t):=by
  intro t
  have loc:auxAt (K:=K) (P:=P) (J:=J) burn t=some (k,i,j,p):=OneLinkVisits.decodeAux ..
  have out:=OneLinkVisits.outPair N burn k i j p
  change (atOld (K:=K) (P:=P) (J:=J) N burn t=none ∧ _) ∨ (∃a:Fin P,_ ∧ atOld (K:=K) (P:=P) (J:=J) N burn t=some (.pair k a false) ∧ _) at out
  rcases out with ⟨no,_⟩|⟨a,_,old,_⟩
  all_goals rw [step];cases p <;> simp [increments,label, *, amount,add,fireMinus,firePlus,Mark.ofCore,SeparableLogisticPivotActions.read,sub_eq_add_neg]

lemma left (w:Model K P J) (N m:ℤ) (burn:ℕ) (k:Fin K) (i:Fin P) (jp:0<J):
    let t:=coreDate J burn k (.pair i true)
    atTime w N m burn (t+1)=shift (-(w.b*(packet w k i).dose)) (atTime w N m burn t):=by
  intro t
  have o:atOld (J:=J) N burn t=some (.pair k i true):=OneLinkVisits.oldCore N jp burn k (.pair i true)
  have a:auxAt (K:=K) (P:=P) (J:=J) burn t=none:=OneLinkVisits.noneLeft burn k i
  rw [step]
  simp [increments,label,o,a,amount,add,shift,Mark.ofCore,SeparableLogisticPivotActions.read,weight,packet,OneLink.blockAt,blockAt,
    ExpandedClock.rankRow_rank,ExpandedClock.rankFirst_rank,Model.coreWeight]

def chart (w:Model K P J) (k:Fin K) (i:Fin P) (j:Fin J) (p:Bool):Scores:=
  let z:=atInner w k i j.val
  let a:=packet w k i
  if p then beforeFirst w.q z (a.left j) else back w.q z (a.left j) (a.right j)

lemma microForward (w:Model K P J) (k:Fin K) (i:Fin P) (j:Fin J):
    fireMinus w.q (weight w (.aux k (rank i true) j false)) (atInner w k i (j.val+1))=chart w k i j true ∧
    firePlus w.q (weight w (.aux k (rank i true) j true)) (chart w k i j true)=atInner w k i j:=by
  obtain ⟨_,_,a,b,c,d⟩:=pair_forward w.q (atInner w k i j) ((packet w k i).left j) ((packet w k i).right j)
  simp only [weight,chart,ExpandedClock.rankRow_rank,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · exact congrArg₂ Scores.mk a b
  · exact congrArg₂ Scores.mk c d
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
