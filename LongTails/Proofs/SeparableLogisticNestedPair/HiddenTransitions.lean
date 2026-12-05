import LongTails.Proofs.SeparableLogisticNestedPair.FiveCalendar
import LongTails.Proofs.SeparableLogisticNestedPair.ClockCompression

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open ExpandedClock
open SeparableLogisticPivotClock
noncomputable section
variable {K P J : ℕ}

def hiddenScores (w:Model K P J) (n:Fin 5→ℝ) : Scores :=
  ⟨-w.b*(n 0+n 1)+(w.g+w.h)*n 2+n 3-w.q*n 4,
   -w.b*(n 0+n 1)+(w.g-w.h)*n 2+n 4-w.q*n 3⟩

lemma hidden_physical (w:Model K P J) (v u:ℝ) (bv:w.b=w.Kx*v) (gv:w.g=w.Kx*u) (n:Fin 5→ℝ) :
    let a:=FiveGram.meanRaw w.Kx v u n
    let d:=FiveGram.fastRaw w.Kx w.h n
    w.hiddenScores n=⟨a+d,a-d⟩ := by
  simp only [hiddenScores,q,FiveGram.meanRaw,FiveGram.fastRaw,bv,gv]
  congr 1 <;> ring

def atTime (w:Model K P J) (N:ℤ) (b t:ℕ) := w.hiddenScores (w.coefficients N b t)
private def push (z v:Scores):Scores:=⟨z.p+v.p,z.m+v.m⟩

private lemma addHidden (w:Model K P J) (x y:Fin 5→ℝ) :
    w.hiddenScores (x+y)=push (w.hiddenScores x) (w.hiddenScores y):=by
  dsimp only [hiddenScores,Pi.add_apply,push];congr 1 <;> ring

private lemma stepAt (w:Model K P J) (N:ℤ) (b:ℕ) (s:Fin (horizon b K P J)) :
    w.atTime N b (s.val+1)=push (w.atTime N b s) (w.hiddenScores (fun i=>w.amount
        (mark N (ModularRead.excess N (s.val-1)) (visitAt N b s) i))) := by
  change w.hiddenScores (w.coefficients N b s + (fun i=>w.amount (w.calendarMark N b s i)))=_
  rw [addHidden,calendarMark,dite_eq_left s.isLt]
  rfl

def firePlus (q v:ℝ) (s:Scores):Scores:=⟨s.p+v,s.m-q*v⟩
def fireMinus (q v:ℝ) (s:Scores):Scores:=⟨s.p-q*v,s.m+v⟩

lemma stepMicro (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (s:Fin (2*P)) (j:Fin J) (p:Bool):
    let t:=date b k s (microSlot j p)
    w.atTime N b (t.val+1)=(if p then firePlus else fireMinus) w.q
      (w.weight (.aux k s j p)) (w.atTime N b t):=by
  intro t
  rw [stepAt]
  change push (w.atTime N b t) (w.hiddenScores (fun i=>w.amount
    (mark N _ (visitAt N b (date b k s (microSlot j p))) i)))=_
  rw [locateMicro]
  cases p <;> simp [mark,amount,hiddenScores,push,firePlus,fireMinus,sub_eq_add_neg]

lemma stepRegular (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (s:Fin (2*P)) :
    let t:=date b k s (zeroSlot J)
    w.atTime N b (t.val+1)=shift (-(w.b*(w.block k s).dose)) (w.atTime N b t):=by
  intro t
  rw [stepAt]
  change push (w.atTime N b t) (w.hiddenScores (fun i=>w.amount
    (mark N _ (visitAt N b (date b k s (zeroSlot J))) i)))=_
  rw [located]
  simp only [localVisit,zeroSlot]
  change push _ (w.hiddenScores (fun i=>w.amount (mark N _ (.old (.pair k (rankRow s) (rankFirst s))) i)))=
    shift (-(w.b*w.coreWeight k (.pair (rankRow s) (rankFirst s)))) _
  cases rankFirst s <;> simp [mark,SeparableLogisticPivotActions.read,Mark.ofCore,amount,hiddenScores,push,shift,weight]

def resetTime (P J b:ℕ) (k:Fin K) (u:ℕ) := offset b (pairs P J) k+(2*pairs P J+u)

private lemma resetVisit {P J:ℕ} (N:ℤ) (b:ℕ) (k:Fin K) (u:ℕ) (hu:u<3):
    ∃h:resetTime P J b k u<horizon b K P J,
    visitAt N b ⟨_,h⟩ = if u=0 then .old (.initial k) else if u=1 then .old (.third k) else .old (.hot k):=by
  have h:2*pairs P J+u<width (pairs P J):=by dsimp [width];omega
  refine ⟨offset_lt k h,?_⟩
  change visit (tick N b ⟨offset b (pairs P J) k+_,_⟩)=_
  have e:=congrArg (visit (P:=P) (J:=J)) (SeparableLogisticPivotClock.block (b:=b) N k _ h)
  apply e.trans
  interval_cases u <;> simp [initial_at,third_at,hot_at,visit]

lemma stepResets (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K):
    let t:=resetTime P J b k
    (w.atTime N b (t 0+1)=shift (-(w.b*w.coreWeight k .initial)) (w.atTime N b (t 0))) ∧
    (w.atTime N b (t 1+1)=middle w.Kx w.b w.g w.h (w.coreWeight k .third) (w.middleMass k) (w.atTime N b (t 1))) ∧
    (w.atTime N b (t 2+1)=shift (-w.b) (w.atTime N b (t 2))) := by
  intro t
  have step (u:ℕ) (hu:u<3) :
      w.atTime N b (t u+1)=push (w.atTime N b (t u)) (w.hiddenScores (fun i=>
        w.amount (mark N (ModularRead.excess N (t u-1))
          (if u=0 then .old (.initial k) else if u=1 then .old (.third k) else .old (.hot k)) i))) := by
    obtain ⟨h,e⟩:=resetVisit (P:=P) (J:=J) N b k u hu
    have f:=stepAt w N b ⟨_,h⟩
    rw [e] at f
    exact f
  refine ⟨?_,?_,?_⟩
  · have eq:=step 0 (by decide)
    change w.atTime N b (_+1)=_ at eq
    rw [eq]
    simp [mark,Mark.ofCore,SeparableLogisticPivotActions.read,amount,hiddenScores,push,shift,weight]
  · have eq:=step 1 (by decide)
    change w.atTime N b (_+1)=_ at eq
    rw [eq]
    simp [mark,Mark.ofCore,SeparableLogisticPivotActions.read,amount,hiddenScores,push,middle,weight,q]
    constructor <;> ring
  · have eq:=step 2 (by decide)
    change w.atTime N b (_+1)=_ at eq
    rw [eq]
    simp [mark,Mark.ofCore,SeparableLogisticPivotActions.read,amount,hiddenScores,push,shift]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model
