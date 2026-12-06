import LongTails.Proofs.SeparableLogisticOneLink.Timeline
import LongTails.Proofs.SeparableLogisticOneLink.FixedPoint

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkPhysical (coefficients)
open OneLinkFamily (score matrix subentry amount)
open OneLinkVisits (label)
open SeparableLogisticMixedEpoch (Frame)
open Shooting (Cube)
variable {K P J:ℕ}
noncomputable section

def mean (K v u:ℝ) (n:Fin 5→ℝ):=K*(n 3+n 4-v*n 0+u*n 2)
def fast:=FiveGram.fastRaw
def readout (f:Frame) (L K v u h:ℝ) (n:Fin 5→ℝ) (i:Fin 5):=
  L*FiveGram.coreReads f n i+OneLinkGram.slow v u i*mean K v u n+
    OneLinkGram.tilt K h i/(1-K)*fast K h n
lemma hidden {w:Model K P J} {v u:ℝ} (bv:w.b=w.Kx*v) (gv:w.g=w.Kx*u) (n:Fin 5→ℝ):
    increments w n=⟨mean w.Kx v u n+fast w.Kx w.h n,mean w.Kx v u n-fast w.Kx w.h n⟩:=by
  simp only [increments,mean,fast,FiveGram.fastRaw,Model.q,bv,gv];congr 1 <;> ring

lemma reads (f:Frame) (L K v u h:ℝ) (ku:1-K≠0) (n:Fin 5→ℝ) (i:Fin 5):
    (∑l:Fin 5,n l*(L*subentry f l i+K*OneLinkGram.slow v u l*OneLinkGram.slow v u i+
      OneLinkGram.tilt K h l*OneLinkGram.tilt K h i/(1-K)))=readout f L K v u h n i:=by
  fin_cases i <;> simp [Fin.sum_univ_succ,subentry,SeparableLogisticMixedRows.gram,readout,FiveGram.coreReads,OneLinkGram.slow,OneLinkGram.tilt,mean,fast,FiveGram.fastRaw] <;> field_simp <;> ring

lemma actual {τ t:ℝ} (δ r j c:ℝ) (N m:ℤ) (burn:ℕ) (x:Cube K P J τ t) (s:ℕ) (i:Fin 5) (ku:1-(OneLinkFamily.physical δ r N j x).Kx≠0):
    let w:=OneLinkFamily.physical δ r N j x
    let v:=OneLinkFamily.slope N j x
    score δ r j c N m burn x s i=readout (Shooting.projected δ r x) (OneLinkFamily.multiplier δ r N j c x) w.Kx v (-2+17*v/8) w.h (coefficients w N m burn s) i:=by
  intro w v
  rw [←reads _ _ _ _ _ _ ku,score,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [coefficients,Finset.sum_mul];rfl

lemma views {w:Model K P J} {v u:ℝ} (bv:w.b=w.Kx*v) (gv:w.g=w.Kx*u) (ku:w.Kx<1) (f:Frame) (L:ℝ) (n:Fin 5→ℝ):
    let x:=increments w n
    let rd:=readout f L w.Kx v u w.h n
    rd 0=L*FiveGram.coreReads f n 0-v*avg x ∧ rd 1=L*FiveGram.coreReads f n 1 ∧
    rd 2=L*FiveGram.coreReads f n 2+u*avg x+w.h/(1-w.Kx)*skew x ∧ rd 3=x.p ∧ rd 4=x.m:=by
  intro x rd
  have e:x=⟨mean w.Kx v u n+fast w.Kx w.h n,mean w.Kx v u n-fast w.Kx w.h n⟩:=hidden bv gv n
  have hp:1-w.Kx≠0:=(sub_pos.mpr ku).ne'
  rw [e]
  have av:avg ⟨mean w.Kx v u n+fast w.Kx w.h n,mean w.Kx v u n-fast w.Kx w.h n⟩=mean w.Kx v u n:=by dsimp [avg];ring
  have sk:skew ⟨mean w.Kx v u n+fast w.Kx w.h n,mean w.Kx v u n-fast w.Kx w.h n⟩=fast w.Kx w.h n:=by dsimp [skew];ring
  rw [av,sk]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [rd,readout,OneLinkGram.slow,OneLinkGram.tilt,FiveGram.coreReads,hp] <;> field_simp <;> ring
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkVisits (label atOld auxAt oldEnd)
open OneLinkPhysical (coefficients)
open OneLinkFamily (amount)
open Startup (integerState)
open SeparableLogisticMixedBurn (Good terminal State)
open OneLinkBurn (counter residue period)
variable {K P J:ℕ}
noncomputable section

lemma start_old (N:ℤ) (b:ℕ) (jp:0<J): atOld (K:=K) (P:=P) (J:=J) N b 0=some .start:=by
  let L:=oldEnd b K P
  have h:0<L:=by dsimp [L,oldEnd,SeparableLogisticPivotClock.length];omega
  have f:OneLinkClock.lift P J (b+1) 0=0:=by simp [OneLinkClock.lift]
  rw [←f,OneLinkVisits.atOld_lift (N:=N) b J jp (⟨0,h⟩:Fin L)]
  exact congrArg some (SeparableLogisticPivotActions.zero N h)
lemma burning_old (N:ℤ) {b i:ℕ} (hi:i<b) (jp:0<J):
    atOld (K:=K) (P:=P) (J:=J) N b (i+1)=some (.burn (integerState N i)):=by
  let L:=oldEnd b K P
  have h:i+1<L:=by dsimp [L,oldEnd,SeparableLogisticPivotClock.length];omega
  have f:OneLinkClock.lift P J (b+1) (i+1)=i+1:=by simp [OneLinkClock.lift,hi]
  rw [←f,OneLinkVisits.atOld_lift (N:=N) b J jp (⟨i+1,h⟩:Fin L)]
  exact congrArg some (SeparableLogisticPivotActions.burning N i hi)

def burnWeights (N m e:ℤ) (x:State):Fin 5→ℝ:=![
  if x.t≠1 then 1 else 0,
  if x.t=1 ∨ x.t= -1 ∧ SeparableLogisticShiftedBurn.index N x<0 then 1 else 0,
  if x.t=1 then 1 else 0,
  if residue N m e x<0 then 1 else 0,
  if residue N m e x<0 then 1 else 0]

lemma actualCounts {N m e:ℤ} {x:State} (ok:Good N x) (i:Fin 5):
    FiveGram.burnWeights (SeparableLogisticShiftedBurn.advance N x) (OneLinkBurn.next N m e x) i =
    FiveGram.burnWeights x e i+burnWeights N m e x i:=by
  rcases ok.1 with ht|ht|ht <;> by_cases sg:residue N m e x<0 <;> by_cases idx:SeparableLogisticShiftedBurn.index N x<0 <;>
    fin_cases i <;> simp [FiveGram.burnWeights,SeparableLogisticShiftedBurn.advance,OneLinkBurn.next,burnWeights,ht,sg,idx] <;> ring

lemma start_label (N m:ℤ) (b:ℕ) (jp:0<J) (i:Fin 5):label (K:=K) (P:=P) (J:=J) N m b 0 i=.half:=by
  have on:=start_old (K:=K) (P:=P) N b jp
  have off:=OneLinkVisits.noneBurn (K:=K) (P:=P) (J:=J) (Nat.zero_le b)
  fin_cases i <;> simp [label,on,off,SeparableLogisticPivotActions.read,Mark.ofCore]
lemma burn_dose (w:Model K P J) (N m:ℤ) {b l:ℕ} (hi:l<b) (jp:0<J) (i:Fin 5):
    amount w (label N m b (l+1) i)=burnWeights N m (counter N m l) (integerState N l) i:=by
  have on:=burning_old (K:=K) (P:=P) N hi jp
  have off:=OneLinkVisits.noneBurn (K:=K) (P:=P) (J:=J) (show l+1≤b by omega)
  fin_cases i <;> simp [label,on,off,SeparableLogisticPivotActions.read,Mark.ofCore,burnWeights,amount]

lemma burn_counts (w:Model K P J) (N m:ℤ) (b:ℕ) (jp:0<J) (live:∀l<b,Good N (integerState N l)):
    ∀l≤b,coefficients w N m b (l+1)=FiveGram.burnWeights (integerState N l) (counter N m l):=by
  intro l;induction l with
  | zero =>
    intro _
    funext i
    simp only [coefficients,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,start_label _ _ _ jp]
    change (1:ℝ)/2=FiveGram.burnWeights ⟨-1,1,1⟩ 0 i
    fin_cases i <;> norm_num [FiveGram.burnWeights]
  | succ l ih =>
    intro h
    have hl:l<b:=by omega
    funext i
    change (∑s∈Finset.range ((l+1)+1),amount w (label N m b s i))=_
    rw [Finset.sum_range_succ]
    change coefficients w N m b (l+1) i+_=_
    rw [ih hl.le,burn_dose w N m hl jp,Startup.integer_succ,counter]
    exact (actualCounts (m:=m) (e:=counter N m l) (live l hl) i).symm

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkVisits (cell base auxDate coreDate)
open OneLinkClock (stride)
open OneLink (packet weight after atInner)
open ExpandedClock (rank)
open Model (firePlus fireMinus)
variable {K P J:ℕ}
noncomputable section

def edge (burn J:ℕ) (k:Fin K) (i:ℕ):=base (P:=P) burn J k+(P-i)*stride J
def microtime (burn:ℕ) (k:Fin K) (i:Fin P) (j:ℕ):=cell k i burn J+(2*J-2*j)

lemma sweepDates (b:ℕ) (k:Fin K) (i:Fin P) (j:Fin J):
    let a:=auxDate b k i j false
    let c:=auxDate b k i j true
    a=microtime (J:=J) b k i (j.val+1) ∧ a+1=c ∧ c+1=microtime (J:=J) b k i j.val:=by
  have jj:=j.isLt
  dsimp only
  simp only [auxDate,microtime,cell,Bool.false_eq_true,ite_false,ite_true];exact ⟨by omega,trivial,by omega⟩

lemma edgeSlot (burn:ℕ) (k:Fin K) (i:Fin P):
    cell k i burn J=edge (P:=P) burn J k (i.val+1) ∧
    coreDate J burn k (.pair i true)=microtime (J:=J) burn k i 0 ∧
    coreDate J burn k (.pair i true)+1=edge (P:=P) burn J k i.val:=by
  have z:=OneLinkVisits.dates (J:=J) burn k i
  have a:P-i.val=P-1-i.val+1:=by omega
  have b:P-(i.val+1)=P-1-i.val:=by omega
  rw [z.1]
  simp only [cell,edge,microtime,a,b,Nat.add_mul,Nat.one_mul,Nat.mul_zero,Nat.sub_zero]
  dsimp only [stride];simp only [true_and];omega

lemma block_chain (w:Model K P J) (k:Fin K) (i:Fin P):
  after w (k.val*P+i.val+1)=atInner w k i J:=by
  change rewind w.q w.b (OneLink.seq _ _ _ _ (k.val*P+i.val)) _ J=_
  rw [OneLink.seq_at];rfl

lemma sweepRun (w:Model K P J) (N m:ℤ) (b:ℕ) (k:Fin K) (i:Fin P) (jp:0<J)
    (start:atTime w N m b (edge (P:=P) b J k (i.val+1))=after w (k.val*P+i.val+1)):
    (∀j≤J,atTime w N m b (microtime (J:=J) b k i j)=atInner w k i j) ∧
    (∀j:Fin J,∀p:Bool,atTime w N m b (auxDate b k i j p)=chart w k i j p) ∧
    atTime w N m b (coreDate J b k (.pair i true))=atInner w k i 0 ∧
    atTime w N m b (edge (P:=P) b J k i.val)=entered w.b (packet w k i) (after w (k.val*P+i.val)):=by
  have g:=edgeSlot (J:=J) b k i
  have begin':atTime w N m b (microtime (J:=J) b k i J)=atInner w k i J:=by
    rw [microtime,Nat.sub_self,Nat.add_zero,g.1,start,block_chain]
  have states(j:ℕ)(hj:j≤J):atTime w N m b (microtime (J:=J) b k i j)=atInner w k i j:=by
    refine Nat.decreasingInduction (motive:=fun j _ => atTime w N m b (microtime (J:=J) b k i j)=atInner w k i j) ?_ begin' hj
    intro l hl h
    let z:Fin J:=⟨l,hl⟩
    have dates:=sweepDates b k i z
    rw [←dates.2.2,micro,←dates.2.1,micro,dates.1,h]
    change firePlus w.q _ (fireMinus w.q _ (atInner w k i (z.val+1)))=atInner w k i z
    rw [(microForward w k i z).1,(microForward w k i z).2]
  refine ⟨states,?_,?_,?_⟩
  · intro j p
    have dates:=sweepDates b k i j
    cases p with
    | false =>rw [dates.1,states _ (by omega)];rfl
    | true =>rw [←dates.2.1,micro,dates.1,states _ (by omega)];exact (microForward w k i j).1
  · rw [g.2.1,states _ (Nat.zero_le _)]
  · rw [←g.2.2,left _ _ _ _ _ _ jp,g.2.1,states _ (Nat.zero_le _)]
    change shift (-(w.b*(packet w k i).dose)) (shift (w.b*(packet w k i).dose) _) = _
    cases entered w.b (packet w k i) (after w (k.val*P+i.val))
    simp [shift]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkVisits (cell base auxDate coreDate oldCore atOld auxAt label)
open OneLinkClock (stride lift)
open OneLink (packet weight after atInner resetDoses)
open OneLinkFamily (amount)
open ExpandedClock (rank)
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticPivotClock (offset inner hot_at block)
variable {K P J:ℕ}
noncomputable section

def lastTime (b:ℕ) (k:Fin K) (u:ℕ):=base (P:=P) b J k+(P*stride J+u)
lemma tailDates (b:ℕ) (k:Fin K):
    coreDate J b k (.initial:Gate P)=lastTime (P:=P) (J:=J) b k 1 ∧
    coreDate J b k (.third:Gate P)=lastTime (P:=P) (J:=J) b k 2:=by
  rw [OneLinkVisits.coreDate_eq,OneLinkVisits.coreDate_eq]
  change _+OneLinkClock.slot P J (2*P)=_ ∧ _+OneLinkClock.slot P J (2*P+1)=_
  have a:=OneLinkClock.tail P J 0
  simp only [Nat.add_zero] at a
  rw [a,OneLinkClock.tail]
  dsimp only [lastTime];omega

lemma oldHot (N:ℤ) (b:ℕ) (k:Fin K) (jp:0<J):
    atOld (K:=K) (P:=P) (J:=J) N b (lastTime (P:=P) (J:=J) b k 3)=some (.hot k):=by
  let L:=SeparableLogisticPivotClock.length b K P
  have h:2*P+2<SeparableLogisticPivotClock.width P:=by dsimp [SeparableLogisticPivotClock.width];omega
  let u:Fin L:=⟨offset b P k+(2*P+2),SeparableLogisticPivotClock.offset_lt k h⟩
  have f:lift P J (b+1) u.val=lastTime (P:=P) (J:=J) b k 3:=by
    change lift P J (b+1) ((b+1+(K-1-k.val)*OneLinkClock.former P)+(2*P+2))=_
    rw [OneLinkClock.dense _ _ _ _ _ h,OneLinkClock.tail];rfl
  rw [←f,OneLinkVisits.atOld_lift (N:=N) b J jp u]
  change some (SeparableLogisticPivotClock.tick N b ⟨_,_⟩)=_
  rw [block N k _ h,hot_at]

lemma restart (w:Model K P J) (N m:ℤ) (b:ℕ) (k:Fin K) (p0:0<P) (jp:0<J):
    let t:=lastTime (P:=P) (J:=J) b k
    let z:=atTime w N m b
    let H:=w.coreWeight k .third
    let d:=resetDoses w k
    z (t 0+1)=z (t 0) ∧ z (t 1+1)=shift (-(w.b*w.coreWeight k .initial)) (z (t 1)) ∧
    z (t 2+1)=⟨(z (t 2)).p+d.p-w.q*d.m+(w.g+w.h)*H,(z (t 2)).m+d.m-w.q*d.p+(w.g-w.h)*H⟩ ∧
    z (t 3+1)=shift (-w.b) (z (t 3)):=by
  intro t z H d
  have step' (i:ℕ): z (t i+1)=add (z (t i)) (increments w (fun l=>amount w (label N m b (t i) l))):=step ..
  have a(i:ℕ)(h:i<4):auxAt (K:=K) (P:=P) (J:=J) b (t i)=none:=OneLinkVisits.noneTail b k i h
  have dt:=tailDates (P:=P) (J:=J) b k
  let iz:Fin P:=⟨0,p0⟩
  have iz':iz.val=0:=rfl
  have s:coreDate J b k (.pair iz false)=t 0:=by
    rw [(OneLinkVisits.dates ..).2]
    change base (P:=P) b J k+(P-1-iz.val)*stride J+stride J=base (P:=P) b J k+(P*stride J+0)
    rw [iz',Nat.sub_zero,Nat.add_zero]
    have add':(P-1)*stride J+stride J=P*stride J:=by rw [←Nat.succ_mul,show (P-1).succ=P by omega]
    omega
  have o0:atOld (P:=P) (J:=J) N b (t 0)=some (.pair k iz false):=s ▸ oldCore N jp b k (.pair iz false)
  have o1:atOld (P:=P) (J:=J) N b (t 1)=some (.initial k):=by dsimp only [t];rw [←dt.1];exact oldCore N jp b k (.initial:Gate P)
  have o2:atOld (P:=P) (J:=J) N b (t 2)=some (.third k):=by dsimp only [t];rw [←dt.2];exact oldCore N jp b k (.third:Gate P)
  have o3:atOld (P:=P) (J:=J) N b (t 3)=some (.hot k):=oldHot N b k jp
  simp only [step' 0,step' 1,step' 2,step' 3]
  simp [increments,label,a _ (by decide : 0<4),a _ (by decide : 1<4),a _ (by decide : 2<4),a _ (by decide : 3<4),
    o0,o1,o2,o3,amount,add,shift,Mark.ofCore,SeparableLogisticPivotActions.read,weight,H,d]
  constructor <;> ring
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkVisits (cell base auxDate coreDate)
open OneLinkClock (stride width)
open OneLink (packet weight after atInner resetDoses)
open SeparableLogisticMixedPivots (Gate)
variable {K P J:ℕ}
noncomputable section
def epochEdge (b P J K i:ℕ):=b+1+(K-i)*width P J

lemma edge_top (b:ℕ) (k:Fin K):edge (P:=P) b J k P=epochEdge b P J K (k.val+1):=by
  dsimp only [edge,epochEdge,base]
  rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero,show K-1-k.val=K-(k.val+1) by omega]
lemma edge_last (b:ℕ) (k:Fin K):lastTime (P:=P) (J:=J) b k 3+1=epochEdge b P J K k.val:=by
  dsimp only [lastTime,epochEdge,base]
  rw [show K-k.val=K-1-k.val+1 by omega,Nat.add_mul,Nat.one_mul]
  dsimp only [width];omega
lemma block_enter (w:Model K P J) (N m:ℤ) (b:ℕ) (k:Fin K) (jp:0<J)
    (enter:atTime w N m b (epochEdge b P J K (k.val+1))=after w ((k.val+1)*P)) :
    ∀i:Fin P,atTime w N m b (edge (P:=P) b J k (i.val+1))=after w (k.val*P+i.val+1):=by
  have all':∀h≤P,0<h→atTime w N m b (edge (P:=P) b J k h)=after w (k.val*P+h):=by
    intro h hi;refine Nat.decreasingInduction (motive:=fun a _ => 0<a→atTime w N m b (edge (P:=P) b J k a)=after w (k.val*P+a)) ?_ ?_ hi
    · intro l hl ih lp
      let i:Fin P:=⟨l,hl⟩
      have a:=sweepRun w N m b k i jp (by simpa only [Nat.add_assoc] using ih (by omega))
      have nz:i.val≠0:=by exact Nat.ne_of_gt lp
      simpa only [packet,OneLink.blockAt,nz,ite_false,entered] using a.2.2.2
    · intro _;rw [edge_top,enter,Nat.add_mul,Nat.one_mul]
  intro i;simpa only [Nat.add_assoc] using all' (i.val+1) i.isLt (by omega)

lemma visits_tail (w:Model K P J) (N m:ℤ) (b:ℕ) (k:Fin K) (pp:0<P) (jp:0<J) (kp:0<w.Kx) (ku:w.Kx<1)
    (enter:atTime w N m b (epochEdge b P J K (k.val+1))=after w ((k.val+1)*P)) :
    let t:=lastTime (P:=P) (J:=J) b k
    let z:=atTime w N m b
    let out:=after w (k.val*P)
    let init:=shift (w.b*w.coreWeight k .initial) (w.gates.mid k)
    z (t 0)=init ∧ z (t 1)=init ∧ z (t 2)=w.gates.mid k ∧ z (t 3)=shift w.b out ∧
    z (epochEdge b P J K k.val)=out:=by
  intro t z out init
  let i:Fin P:=⟨0,pp⟩
  have enter':=block_enter w N m b k jp enter i
  have fin:=(sweepRun w N m b k i jp enter').2.2.2
  have pos:edge (P:=P) b J k i.val=t 0:=by simp [t,edge,lastTime,i]
  have st:z (t 0)=init:=by
    rw [←pos];change atTime _ _ _ _ _=_
    rw [fin];simp only [entered,packet,OneLink.blockAt,i,ite_true];rfl
  have forward:=restart w N m b k pp jp
  have eq:=OneLinkSlot.reset kp ku w.b w.g w.h (w.coreWeight k .third) (w.coreWeight k .initial) out (w.gates.mid k)
  have d (h:ℕ):t h+1=t (h+1):=by dsimp only [t,lastTime];omega
  change z (t 0+1)=z (t 0) ∧ z (t 1+1)=shift _ (z (t 1)) ∧ z (t 2+1)=⟨(z (t 2)).p+_ - _ +_,(z (t 2)).m+_ - _ +_⟩ ∧ z (t 3+1)=shift _ (z (t 3)) at forward
  have s1:z (t 1)=init:=by rw [←d 0,forward.1,st]
  have s2:z (t 2)=w.gates.mid k:=by rw [←d 1,forward.2.1,s1];exact eq.1
  have s3:z (t 3)=shift w.b out:=by rw [←d 2,forward.2.2.1,s2];exact eq.2.1
  refine ⟨st,s1,s2,s3,?_⟩
  have ending:t 3+1=epochEdge b P J K k.val:=edge_last b k
  rw [←ending,forward.2.2.2,s3]
  cases out;simp [shift]

lemma epoch (w:Model K P J) (N m:ℤ) (b:ℕ) (pp:0<P) (jp:0<J) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:atTime w N m b (b+1)=after w (K*P)) :
    ∀i≤K,atTime w N m b (epochEdge b P J K i)=after w (i*P):=by
  intro i hi
  refine Nat.decreasingInduction (motive:=fun i _=>atTime w N m b (epochEdge b P J K i)=after w (i*P)) ?_ ?_ hi
  · intro l hl ih
    exact (visits_tail w N m b ⟨l,hl⟩ pp jp kp ku ih).2.2.2.2
  · simpa only [epochEdge,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using launch

lemma regular (w:Model K P J) (N m:ℤ) (b:ℕ) (pp:0<P) (jp:0<J) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:atTime w N m b (b+1)=after w (K*P)) (k:Fin K) (i:Fin P):
    (∀j:Fin J,∀p:Bool,atTime w N m b (auxDate b k i j p)=chart w k i j p) ∧
    atTime w N m b (coreDate J b k (.pair i true))=atInner w k i 0:=by
  have e:=epoch w N m b pp jp kp ku launch _ k.isLt
  have r:=sweepRun w N m b k i jp (block_enter w N m b k jp e i)
  exact ⟨r.2.1,r.2.2.1⟩

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open OneLinkPhysical (coefficients)
open OneLinkFamily (X Hardware Matches physical slope)
open Startup (integerState)
open SeparableLogisticMixedBurn (Good terminal State)
open OneLinkBurn (counter residue period)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
variable {δ r j c B:ℝ} {N:ℤ} {burn:ℕ}
noncomputable section
def multiplierIndex (N:ℤ) (j:ℝ):ℤ:=(OneLinkScale.factor (N:ℝ) j:ℤ)
lemma launchData (x:X δ N j) (h:Hardware δ r N j c):
    let m:=multiplierIndex N j
    let w:=physical δ r N j x
    let v:=slope N j x
    let u:=-2+17*v/8
    let y:=w.b*Shooting.launch x true
    let z:=w.b*Shooting.launch x false
    0<m ∧ 100*m<period N ∧ w.b=w.Kx*v ∧ w.g=w.Kx*u ∧ w.g= -2*w.Kx+17*w.b/8 ∧
    w.b*(47*(N:ℝ)-8)+8*(y+z)=32*w.Kx*(m:ℝ):=by
  intro m w v u y z
  let yy:=Shooting.launch x true
  let zz:=Shooting.launch x false
  have jpos:0<j:=by linarith only [h.sweep]
  have Mpos:0<m:=by dsimp only [m,multiplierIndex,OneLinkScale.factor];exact_mod_cast BurnScale.positive _
  have a:=OneLinkScale.resources h.size jpos h.fit h.raw (Shooting.launch_range x true) (Shooting.launch_range x false)
  have mz:(m:ℝ)=(OneLinkScale.factor N j:ℝ):=by dsimp only [m,multiplierIndex];push_cast;rfl
  have ub:512*(m:ℝ)≤N:=mz.symm ▸ a.2.2.2.1
  have nn:(100:ℤ)≤N:=by exact_mod_cast h.size
  have u0:512*m≤N:=by exact_mod_cast ub
  have gin:=h.calibrated
  have ratio:32*(m:ℝ)/(47*(N:ℝ)-8+8*(yy+zz))=v:=mz.symm ▸ a.2.2.1
  have den:0<47*(N:ℝ)-8+8*(yy+zz):=by linarith only [h.size,(Shooting.launch_range x true).1,(Shooting.launch_range x false).1]
  have eq:= (div_eq_iff den.ne').mp ratio
  refine ⟨Mpos,by dsimp [period];omega,?_,?_,?_,?_⟩
  · change v/j=(1/j)*v;ring
  · change u/j=(1/j)*u;ring
  · change (-2+17*v/8)/j= -2*(1/j)+17*(v/j)/8;ring
  · change (v/j)*(47*(N:ℝ)-8)+8*((v/j)*yy+(v/j)*zz)=32*(1/j)*(m:ℝ)
    linear_combination -(1/j)*eq

lemma entrance (x:X δ N j) (h:Hardware δ r N j c)
    (M:Matches x r c B (multiplierIndex N j) burn)
    (live:∀l<burn,Good N (integerState N l)) (end':terminal N (integerState N burn)):
    let w:=physical δ r N j x
    atTime w N (multiplierIndex N j) burn (burn+1)=OneLink.after w (epochs δ*pairs δ 16384):=by
  intro w
  let m:=multiplierIndex N j
  let v:=slope N j x
  let u:=-2+17*v/8
  let y:=w.b*Shooting.launch x true
  let z:=w.b*Shooting.launch x false
  let A:=integerState N burn
  let e:=counter N m burn
  have hp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity [show 0<j by linarith only [h.sweep]])
  have bounds:=launchData x h
  have tr:=OneLinkBurn.horizon bounds.1 bounds.2.1 live burn le_rfl
  have ct:=burn_counts w N m burn hp live burn le_rfl
  have yme:=OneLinkBurn.mean_eq (K:=w.Kx) bounds.1 A (e:=e) bounds.2.2.2.2.2
  let W:=FiveGram.burnWeights A e
  have ym:mean w.Kx v u W=OneLinkBurn.Y N m e w.b y z A:=by
    change w.Kx*(W 3+W 4-v*W 0+u*W 2)=_
    change (-w.b)*W 0+(-2*w.Kx+17*w.b/8)*W 2+w.Kx*(W 3+W 4)=_ at yme
    rw [←yme,←bounds.2.2.2.2.1,bounds.2.2.1,bounds.2.2.2.1]
    ring
  have dm:fast w.Kx w.h W=(y-z)/2*((A.v:ℝ)/N):=by
    rw [show fast w.Kx w.h W=w.h*(A.v:ℝ)/2 from FiveGram.burnFast A e w.Kx w.h]
    change ((w.b*(Shooting.launch x true-Shooting.launch x false))/(N:ℝ))*(A.v:ℝ)/2=_
    dsimp only [y,z];ring
  have e0:0<N:=by exact_mod_cast (show 0<(N:ℝ) by linarith only [h.size])
  have pp:=OneLinkBurn.terminalRead e0 bounds.1 bounds.2.1 end' tr w.b y z
  have mm:=OneLinkBurn.terminalRead e0 bounds.1 bounds.2.1 end' tr w.b z y
  have eq:=OneLinkFamily.start_hidden h M
  change atTime w N m burn (burn+1)=_
  rw [atTime,ct,hidden bounds.2.2.1 bounds.2.2.2.1]
  change Scores.mk (mean w.Kx v u W+fast w.Kx w.h W) (mean w.Kx v u W-fast w.Kx w.h W)=_
  rw [ym,dm]
  conv_rhs=>rw [←show Scores.mk (OneLink.after w (epochs δ*pairs δ 16384)).p (OneLink.after w (epochs δ*pairs δ 16384)).m=OneLink.after w (epochs δ*pairs δ 16384) from rfl]
  apply congrArg₂ Scores.mk
  · exact pp.trans eq.1.symm
  · refine (show _=OneLinkBurn.read N m e w.b z y A by dsimp [OneLinkBurn.read,OneLinkBurn.Y];ring).trans (mm.trans eq.2.symm)
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
