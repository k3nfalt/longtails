import LongTails.Proofs.SeparableLogisticNestedPair.PairSweep
import LongTails.Proofs.SeparableLogisticPairExtension.Dates
import LongTails.Proofs.SeparableLogisticNestedPair.ContinuousCalendar
import LongTails.Proofs.SeparableLogisticPairExtension.Geometry
import LongTails.Proofs.SeparableLogisticPairExtension.Clock

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair

noncomputable section

def addBlock (s : Scores) (u v t : ℝ) : Scores := ⟨s.p+u*t,s.m+v*t⟩

lemma insertBlock {q b u v t m τ : ℝ} (qlo : 1/2≤q) (qu : q≤1)
    (bp : 0<b) (ul : b≤u) (uu : u≤2*b) (vl : b≤v) (vu : v≤2*b)
    (mp : 0<m) (mt : m≤t) (tu : t≤32) (tn : 0≤τ) (heat : 65536*τ≤b*m)
    (s : Scores) (sn : 0≤s.p ∧ 0≤s.m) (fit : mass s≤b)
    (J : ℕ) (depth : (1:ℝ)/2048≤(q^2)^J ∧ (q^2)^J≤1/1024)
    (l r : ℕ→ℝ) (lo : ∀j,0≤l j ∧ 0≤r j) (hi : ∀j,l j≤τ ∧ r j≤τ) :
    let a:=addBlock s u v t
    let p:=walk q a l r
    (∀j<J,b*m/8192≤first (p j) (l j) ∧ b*m/8192≤second q (p j) (l j) (r j)) ∧
      0≤(p J).p ∧ 0≤(p J).m ∧ mass (p J)≤b := by
  intro a p
  have qp : 0<q := by linarith
  have tp := mp.trans_le mt
  have bm := mul_pos bp mp
  have gain (x : ℝ) (xl : b≤x) (xu : x≤2*b) : b*m≤x*t ∧ x*t≤64*b := by
    constructor
    · exact mul_le_mul xl mt mp.le (bp.le.trans xl)
    · have h:=mul_le_mul xu tu tp.le (by positivity : (0:ℝ)≤2*b)
      linarith only [h]
  have gu := gain u ul uu
  have gv := gain v vl vu
  have ap : b*m≤a.p := by change b*m≤s.p+u*t;linarith only [sn.1,gu.1]
  have am : b*m≤a.m := by change b*m≤s.m+v*t;linarith only [sn.2,gv.1]
  have an := (bm.le.trans ap)
  have mn := (bm.le.trans am)
  have yl : b*m≤Y q a := am.trans (le_add_of_nonneg_right (mul_nonneg qp.le an))
  have yn := bm.le.trans yl
  have yu : Y q a≤129*b := by
    have h:=mul_le_of_le_one_left an qu
    dsimp only [Y,a,addBlock,mass] at h fit ⊢
    linarith only [h,fit,gu.2,gv.2]
  have slack : b*m/8192+3*τ≤q*((q^2)^J*Y q a) := by
    have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right depth.1 yn) qp.le
    have h':=mul_le_mul_of_nonneg_right qlo yn
    nlinarith only [h,h',heat,yl,bm.le]
  have init : b*m/8192+τ≤a.p := by linarith only [heat,ap,bm.le]
  have d:=doses qp qu tn a l r lo hi J init yn slack
  have dn : 0≤b*m/8192 := by positivity
  have nn:=nonneg qp.le a l r lo J ⟨an,mn⟩ (fun j hj=>dn.trans (d j hj).2)
  refine ⟨d,nn.1,nn.2,?_⟩
  have yy:=(range qp.le qu tn a l r lo hi J).2
  have dec:=mul_le_mul_of_nonneg_right depth.2 yn
  have disc:=mul_nonneg tn (pow_nonneg (sq_nonneg q) J)
  have obs:=mul_le_mul_of_nonneg_right qlo nn.1
  have cap:=mul_le_mul_of_nonneg_left (mt.trans tu) bp.le
  dsimp only [mass,p,Y] at ⊢ yy obs dec yu
  nlinarith only [yy,dec,yu,heat,cap,disc,obs,nn.2,bp.le]

end

end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair
open SeparableLogisticNestedPair.Shooting (ContinuousScores walk_cont)
noncomputable section

structure Schedule where
  rate : ℝ
  plus : ℝ
  minus : ℝ
  length : ℕ
  weight : ℕ → ℝ
  left : ℕ → ℕ → ℝ
  right : ℕ → ℕ → ℝ

def Schedule.stop (D : Schedule) : ℕ → Scores
  | 0 => ⟨0,0⟩
  | h+1 => walk D.rate (addBlock (D.stop h) D.plus D.minus (D.weight h)) (D.left h) (D.right h) D.length

def Schedule.endOfSweep (D : Schedule) (h : ℕ) := addBlock (D.stop h) D.plus D.minus (D.weight h)

def Schedule.stage (D : Schedule) (h : ℕ) := walk D.rate (D.endOfSweep h) (D.left h) (D.right h)

structure Admissible (D : Schedule) (b m τ : ℝ) (C : ℕ) : Prop where
  qlo : 1/2≤D.rate
  qu : D.rate≤1
  bp : 0<b
  ul : b≤D.plus
  uu : D.plus≤2*b
  vl : b≤D.minus
  vu : D.minus≤2*b
  mp : 0<m
  tn : 0≤τ
  heat : 65536*τ≤b*m
  depth : (1:ℝ)/2048≤(D.rate^2)^D.length ∧ (D.rate^2)^D.length≤1/1024
  low : ∀h<C,m≤D.weight h
  high : ∀h<C,D.weight h≤32
  leftBox : ∀h<C,∀j,D.left h j∈Set.Icc (0:ℝ) τ
  rightBox : ∀h<C,∀j,D.right h j∈Set.Icc (0:ℝ) τ

variable {D : Schedule} {C : ℕ} {b m τ : ℝ}

lemma Admissible.successor (A : Admissible D b m τ C) {h : ℕ} (hc : h<C)
    (seed : 0≤(D.stop h).p ∧ 0≤(D.stop h).m ∧ mass (D.stop h)≤b) :
    (∀j<D.length,b*m/8192≤first (D.stage h j) (D.left h j) ∧
      b*m/8192≤second D.rate (D.stage h j) (D.left h j) (D.right h j)) ∧
    0≤(D.stop (h+1)).p ∧ 0≤(D.stop (h+1)).m ∧ mass (D.stop (h+1))≤b :=
  insertBlock A.qlo A.qu A.bp A.ul A.uu A.vl A.vu A.mp (A.low h hc) (A.high h hc)
    A.tn A.heat _ ⟨seed.1,seed.2.1⟩ seed.2.2 _ A.depth _ _
    (fun j=>⟨(A.leftBox h hc j).1,(A.rightBox h hc j).1⟩)
    (fun j=>⟨(A.leftBox h hc j).2,(A.rightBox h hc j).2⟩)

lemma Admissible.bounds (A : Admissible D b m τ C) {h : ℕ} (hc : h≤C) :
    0≤(D.stop h).p ∧ 0≤(D.stop h).m ∧ mass (D.stop h)≤b := by
  induction h with
  | zero => exact ⟨le_rfl,le_rfl,by change 0+0≤b;linarith only [A.bp]⟩
  | succ h ih => exact (A.successor (by omega) (ih (by omega))).2

lemma Admissible.phases (A : Admissible D b m τ C) {h : ℕ} (hc : h<C) {j : ℕ} (jt : j<D.length) :
    let a:=D.stage h j
    let f:=first a (D.left h j)
    let s:=second D.rate a (D.left h j) (D.right h j)
    b*m/8192≤f ∧ b*m/8192≤s ∧ f≤129*b ∧ s≤129*b ∧
      D.rate*(b*m/8192)≤(beforeFirst D.rate a (D.left h j)).m ∧
      D.rate*(b*m/8192)≤(D.stage h (j+1)).p := by
  intro a f s
  have last:=A.bounds hc.le
  have run:= (A.successor hc last).1
  have paid:0≤D.weight h:=A.mp.le.trans (A.low h hc)
  have p:=mul_nonneg (A.bp.le.trans A.ul) paid
  have n:=mul_nonneg (A.bp.le.trans A.vl) paid
  have nn : 0≤(D.endOfSweep h).p ∧ 0≤(D.endOfSweep h).m:=
    ⟨add_nonneg last.1 p,add_nonneg last.2.1 n⟩
  have cap : mass (D.endOfSweep h)≤129*b:=by
    have one:=mul_le_mul A.uu (A.high h hc) paid (by linarith only [A.bp])
    have two:=mul_le_mul A.vu (A.high h hc) paid (by linarith only [A.bp])
    dsimp only [Schedule.endOfSweep,addBlock,mass]
    have l:=last.2.2
    dsimp only [mass] at l
    linarith only [one,two,l]
  have small:=microBounds (by linarith only [A.qlo] : 0≤D.rate) A.qu
    (by positivity [A.mp,A.bp] : 0≤b*m/8192) _ nn (D.left h) (D.right h)
    (fun j=>⟨(A.leftBox h hc j).1,(A.rightBox h hc j).1⟩) D.length run j jt
  exact ⟨(run j jt).1,(run j jt).2,small.1.trans cap,small.2.1.trans cap,small.2.2.1,small.2.2.2⟩

def reversedWeight {K P J : ℕ} (w : Model K P J) (N : ℤ) (burn h : ℕ) :=
  let j:=Dates.count K P J-1-h
  Dates.cumulative w N burn (Dates.time burn P J (j+1))-
    Dates.cumulative w N burn (Dates.time burn P J j)

lemma reversedBounds {K P J : ℕ} {w : Model K P J} {η e : ℝ} (W : Model.Windows w η e)
    (N : ℤ) (burn h : ℕ) (ht : h<Dates.count K P J) (pp : 0<P) (jp : 0<J) :
    reversedWeight w N burn h∈Set.Icc (w.b*SeparableLogisticMixedPivots.lower w.δ P/8192) 32 := by
  let j:=Dates.count K P J-1-h
  have hj:j<Dates.count K P J:=by dsimp only [j];omega
  have paid:=Dates.payment W N burn j hj pp jp
  exact ⟨paid.1,paid.2.trans (by norm_num)⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair
noncomputable section

def pairUpdate (q : ℝ) (s : Scores) (side : Bool) (w : ℝ) : Scores :=
  if side then ⟨s.p+w,s.m-q*w⟩ else ⟨s.p-q*w,s.m+w⟩

def Schedule.amount (D : Schedule) (h j : ℕ) (side : Bool) :=
  if side then first (D.stage h j) (D.left h j)
  else second D.rate (D.stage h j) (D.left h j) (D.right h j)

def Schedule.pre (D : Schedule) (h j : ℕ) (side : Bool) :=
  if side then beforeFirst D.rate (D.stage h j) (D.left h j) else D.stage h (j+1)

lemma Schedule.forward (D : Schedule) (h j : ℕ) :
    pairUpdate D.rate (D.pre h j false) false (D.amount h j false)=D.pre h j true ∧
    pairUpdate D.rate (D.pre h j true) true (D.amount h j true)=D.stage h j := by
  have a:=pair_forward D.rate (D.stage h j) (D.left h j) (D.right h j)
  constructor
  · change Scores.mk _ _=Scores.mk _ _
    exact congrArg₂ Scores.mk a.2.2.1 a.2.2.2.1
  · exact congrArg₂ Scores.mk a.2.2.2.2.1 a.2.2.2.2.2

def Schedule.during (D : Schedule) (h d : ℕ) :=
  if d<2*D.length then D.pre h (D.length-1-d/2) (decide (d%2=1))
  else D.endOfSweep h

lemma Schedule.start (D : Schedule) (h : ℕ) (lp : 0<D.length) :
    D.during h 0=D.stop (h+1) := by
  simp only [Schedule.during,ite_eq_left (by omega : 0<2*D.length),Nat.zero_div,Nat.sub_zero,
    Nat.zero_mod,zero_ne_one,decide_false,Schedule.pre,Bool.false_eq_true,ite_false]
  rw [show D.length-1+1=D.length by omega]
  rfl

lemma Schedule.finish (D : Schedule) (h : ℕ) : D.during h (2*D.length)=D.endOfSweep h := by
  simp [Schedule.during]

lemma Schedule.advance (D : Schedule) (h d : ℕ) (inside : d<2*D.length) :
    let j:=D.length-1-d/2
    let plus:=decide (d%2=1)
    pairUpdate D.rate (D.during h d) plus (D.amount h j plus)=D.during h (d+1) := by
  intro j plus
  have fit:=D.forward h j
  have rd : D.during h d=D.pre h j plus:=by simp only [Schedule.during,ite_eq_left inside];rfl
  rw [rd]
  by_cases ev:d%2=1
  · have eq:plus=true:=decide_eq_true ev
    rw [eq,fit.2]
    by_cases last : d+1=2*D.length
    · rw [last,D.finish,show j=0 by dsimp only [j];omega]
      rfl
    · have left:d+1<2*D.length:=by omega
      have rev:D.length-1-(d+1)/2+1=j:=by dsimp only [j];omega
      simp only [Schedule.during,ite_eq_left left,decide_eq_false (by omega : ¬(d+1)%2=1),
        Schedule.pre,Bool.false_eq_true,ite_false,rev]
  · have eq:plus=false:=decide_eq_false ev
    rw [eq,fit.1]
    have left:d+1<2*D.length:=by omega
    have rev:D.length-1-(d+1)/2=j:=by dsimp only [j];omega
    simp only [Schedule.during,ite_eq_left left,decide_eq_true (by omega : (d+1)%2=1),rev]

lemma Schedule.entryRead (D : Schedule) (h j : ℕ) (side : Bool) :
    (if side then (D.pre h j side).p else (D.pre h j side).m)=
      (if side then D.left h j else D.right h j) := by
  cases side <;> rfl

lemma correction_window {k m b : ℝ} {u : Tilt} (kp : 0<k) (ku : k<1) (p : b≤k*u.plus)
    (n : b≤k*u.minus) (bp : 0≤b) (mp : 0≤m) (s : Scores) (l r : ℕ→ℝ) (J : ℕ) (raw : ℝ)
    (paid : ∀j<J,m≤first (walk (1-2*k) s l r j) (l j) ∧
      m≤second (1-2*k) (walk (1-2*k) s l r j) (l j) (r j)) {j : ℕ} (hj : j<J) :
    let a:=walk (1-2*k) s l r j
    let f:=beforeFirst (1-2*k) a (l j)
    let e:=back (1-2*k) a (l j) (r j)
    let z:=raw+u.correction k s.p s.m
    z+b*m≤raw+u.correction k f.p f.m ∧ z+b*m≤raw+u.correction k e.p e.m := by
  have e (v : Scores) : u.correction k v.p v.m=oldCorrection k (-u.mean) (-(k*u.skew)) v := by
    dsimp [Tilt.correction,oldCorrection,avg,skew];ring
  intro a f g z
  dsimp only [z]
  rw [e s,e f,e g]
  exact oldGuard kp ku mp bp (v:= -u.mean) (h:= -(k*u.skew))
      (by dsimp only [Tilt.mean,Tilt.skew];nlinarith only [p])
      (by dsimp only [Tilt.mean,Tilt.skew];nlinarith only [n]) s l r J raw paid j hj

end
end LongTails.Proofs.SeparableLogisticPairExtension
