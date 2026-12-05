import LongTails.Proofs.SeparableLogisticNestedPair.HiddenBlock

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open ExpandedClock SeparableLogisticPivotClock
noncomputable section
variable {K P J:ℕ}

def epochEdge (b P J:ℕ) (K i:ℕ):=b+1+(K-i)*width (pairs P J)

private lemma epoch_start (b:ℕ) (k:Fin K) :
    edge (P:=P) J b k (2*P)=epochEdge b P J K (k.val+1) :=by
  dsimp only [edge,epochEdge,offset]
  rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero,show K-1-k.val=K-(k.val+1) by omega]

private lemma epoch_finish (b:ℕ) (k:Fin K) :
    resetTime P J b k 2+1=epochEdge b P J K k.val :=by
  dsimp only [resetTime,epochEdge,offset]
  have eq:K-k.val=(K-1-k.val)+1:=by have:=k.isLt;omega
  rw [eq,Nat.add_mul,Nat.one_mul]
  dsimp [width];omega

private lemma edges_in_epoch (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K)
    (enter:w.atTime N b (epochEdge b P J K (k.val+1))=w.after ((k.val+1)*(2*P))) :
    ∀ i : ℕ, 0 < i → i ≤ 2*P → w.atTime N b (edge (P:=P) J b k i)=w.after (k.val*(2*P)+i) := by
  intro i lo hi
  revert lo
  refine Nat.decreasingInduction (motive:=fun i _ => 0 < i → w.atTime N b (edge (P:=P) J b k i)=w.after (k.val*(2*P)+i)) ?_ ?_ hi
  · intro l h ih lp
    let s:Fin (2*P):=⟨l,h⟩
    have st:=ih (by omega)
    change w.atTime N b (edge (P:=P) J b k (s.val+1))=w.after (k.val*(2*P)+(s.val+1)) at st
    have input:w.atTime N b (edge (P:=P) J b k (s.val+1))=w.after (blockNo k s+1):=by simpa only [blockNo,Nat.add_assoc] using st
    have out:=(sweepRun w N b k s input).2.2.2
    have sn:s.val≠0:=Nat.ne_of_gt lp
    simpa only [entered,block,blockAt,sn,ite_false,blockNo] using out
  · intro _
    rw [epoch_start,enter,Nat.add_mul,Nat.one_mul]

private lemma block_enter (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (s:Fin (2*P))
    (enter:w.atTime N b (epochEdge b P J K (k.val+1))=w.after ((k.val+1)*(2*P))) :
    w.atTime N b (edge (P:=P) J b k (s.val+1))=w.after (blockNo k s+1) := by
  simpa only [blockNo,Nat.add_assoc] using edges_in_epoch w N b k enter (s.val+1) (Nat.zero_lt_succ _) s.isLt

lemma epoch_resets (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (enter:w.atTime N b (epochEdge b P J K (k.val+1))=w.after ((k.val+1)*(2*P))) :
    let t:=resetTime P J b k
    w.atTime N b (t 0)=w.coreChart k .initial ∧
    w.atTime N b (t 1)=w.coreChart k .third ∧
    w.atTime N b (t 2)=shift w.b (w.after (k.val*(2*P))) ∧
    w.atTime N b (epochEdge b P J K k.val)=w.after (k.val*(2*P)) :=by
  intro t
  let s:Fin (2*P):=⟨0,by omega⟩
  have last:=(sweepRun w N b k s (block_enter w N b k s enter)).2.2.2
  have zero:edge (P:=P) J b k s.val=t 0:=by simp [s,t,edge,resetTime,pairs,Nat.mul_assoc]
  have ini:w.atTime N b (t 0)=w.coreChart k .initial:=by
    rw [←zero,last]
    rfl
  have steps:=stepResets w N b k
  have rr:=resetReplay kp ku w.b w.g w.h (w.coreWeight k .third) (w.coreWeight k .initial)
    (w.after (k.val*(2*P))) (w.gates.mid k)
  have t01:t 0+1=t 1:=by dsimp [t,resetTime];omega
  have t12:t 1+1=t 2:=by dsimp [t,resetTime];omega
  have mid:w.atTime N b (t 1)=w.coreChart k .third:=by
    rw [←t01,steps.1,ini];exact rr.1
  have hot:w.atTime N b (t 2)=shift w.b (w.after (k.val*(2*P))):=by
    rw [←t12,steps.2.1,mid]; simpa only [coreChart,middleMass,rr.1] using rr.2.1
  refine ⟨ini,mid,hot,?_⟩
  rw [←epoch_finish,steps.2.2,hot]
  cases w.after (k.val*(2*P));simp [shift]

lemma epoch_trajectory (w:Model K P J) (N:ℤ) (b:ℕ) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:w.atTime N b (b+1)=w.after (K*(2*P))) :
    ∀i≤K,w.atTime N b (epochEdge b P J K i)=w.after (i*(2*P)):=by
  intro i hi
  refine Nat.decreasingInduction (motive:=fun i _ => w.atTime N b (epochEdge b P J K i)=w.after (i*(2*P))) ?_ ?_ hi
  · intro j h ih
    let k:Fin K:=⟨j,h⟩
    exact (epoch_resets w N b k Ppos kp ku ih).2.2.2
  · simpa only [epochEdge,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using launch

lemma aux_trajectory (w:Model K P J) (N:ℤ) (b:ℕ) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:w.atTime N b (b+1)=w.after (K*(2*P))) (k:Fin K) (s:Fin (2*P)) (j:Fin J) (side:Bool) :
    w.atTime N b (date b k s (microSlot j side))=w.macroChart k s j side :=by
  have e:=epoch_trajectory w N b Ppos kp ku launch (k.val+1) k.isLt
  exact (sweepRun w N b k s (block_enter w N b k s e)).2.1 j side

lemma core_trajectory (w:Model K P J) (N:ℤ) (b:ℕ) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:w.atTime N b (b+1)=w.after (K*(2*P))) (k:Fin K) (a:SeparableLogisticMixedPivots.Gate P) :
    w.atTime N b (gateDate J b k a)=w.coreChart k a :=by
  have e:=epoch_trajectory w N b Ppos kp ku launch (k.val+1) k.isLt
  cases a with
  | pair i side =>
    have v:=(sweepRun w N b k (rank i side) (block_enter w N b k (rank i side) e)).2.2.1
    simpa only [gateDate,rankRow_rank,rankFirst_rank] using v
  | third => exact (epoch_resets w N b k Ppos kp ku e).2.1
  | initial => exact (epoch_resets w N b k Ppos kp ku e).1

lemma hot_trajectory (w:Model K P J) (N:ℤ) (b:ℕ) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:w.atTime N b (b+1)=w.after (K*(2*P))) (k:Fin K) :
    w.atTime N b (resetTime P J b k 2)=shift w.b (w.after (k.val*(2*P))) :=
  (epoch_resets w N b k Ppos kp ku (epoch_trajectory w N b Ppos kp ku launch (k.val+1) k.isLt)).2.2.1

def visitChart (w:Model K P J) : Visit K P J → Scores
  | .old (.pair k i side) => w.coreChart k (.pair i side)
  | .old (.initial k) => w.coreChart k .initial
  | .old (.third k) => w.coreChart k .third
  | .old (.hot k) => shift w.b (w.after (k.val*(2*P)))
  | .aux k s j side => w.macroChart k s j side
  | _ => ⟨0,0⟩

lemma visit_trajectory (w:Model K P J) (N:ℤ) (b:ℕ) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:w.atTime N b (b+1)=w.after (K*(2*P))) (t:Fin (horizon b K P J)) (late:b<t.val) :
    w.atTime N b t=w.visitChart (visitAt N b t) :=by
  obtain ⟨k,i,hi,addr⟩:=SeparableLogisticClockAddress.split_time t late
  by_cases regular:i<2*pairs P J
  · let a:Fin (2*pairs P J):=⟨2*pairs P J-1-i,by omega⟩
    let s:=owner a
    let u:=offsetIn a
    have eq:t=date b k s u:=by
      apply Fin.ext
      change t.val=offset b (pairs P J) k+regularOffset (merge (owner a) (offsetIn a))
      rw [merge_inv,addr];dsimp only [regularOffset,a];omega
    rw [eq]
    by_cases z:u.val=0
    · have hz:u=zeroSlot J:=Fin.ext z
      rw [hz,located]
      change w.atTime N b (date _ _ _ _) = w.coreChart k (.pair (rankRow s) (rankFirst s))
      have v:=core_trajectory w N b Ppos kp ku launch k (.pair (rankRow s) (rankFirst s))
      simpa only [gateDate,unrank] using v
    · let j:Fin J:=⟨(u.val-1)/2,by have H:=u.isLt;dsimp only [stride] at H;omega⟩
      let side:=decide (u.val%2=1)
      have eq':u=microSlot j side:=by
        apply Fin.ext
        by_cases odd : u.val%2=1
        · simp only [microSlot,j,side,odd,decide_true,ite_true];omega
        · simp only [microSlot,j,side,odd,decide_false,Bool.false_eq_true,ite_false];omega
      rw [eq',locateMicro]
      exact aux_trajectory w N b Ppos kp ku launch k s j side
  · let j:=i-2*pairs P J
    have eq:i=2*pairs P J+j:=by dsimp only [j];omega
    have jc:j<3:=by dsimp only [width] at hi;omega
    have h:t.val=resetTime P J b k j:=by rw [addr,eq];rfl
    have V:visitAt N b t=visit (SeparableLogisticPivotClock.inner (pairs P J) k i):=by
      have e : t=(⟨offset b _ k+i,offset_lt k hi⟩:Fin (horizon b K P J)):=Fin.ext addr
      exact e ▸ congrArg visit (SeparableLogisticPivotClock.block (b:=b) N k i hi)
    rw [V,h,eq]
    interval_cases j
    · simpa only [Nat.add_zero,initial_at,visit,visitChart] using! core_trajectory w N b Ppos kp ku launch k .initial
    · simpa only [third_at,visit,visitChart] using! core_trajectory w N b Ppos kp ku launch k .third
    · simpa only [hot_at,visit,visitChart] using! hot_trajectory w N b Ppos kp ku launch k

lemma physical_visit (w : Model K P J) (N : ℤ) (b : ℕ) (Ppos : 0 < P)
    (kp : 0 < w.Kx) (ku : w.Kx < 1) (v u : ℝ) (bv : w.b = w.Kx*v) (gv : w.g = w.Kx*u)
    (launch : w.atTime N b (b+1) = w.after (K*(2*P)))
    (t : Fin (horizon b K P J)) (late : b < t.val) :
    let n := w.coefficients N b t
    let a := FiveGram.meanRaw w.Kx v u n
    let d := FiveGram.fastRaw w.Kx w.h n
    (⟨a+d,a-d⟩ : Scores) = w.visitChart (visitAt N b t) :=
  (w.hidden_physical v u bv gv _).symm.trans (w.visit_trajectory N b Ppos kp ku launch t late)

lemma terminal_trajectory (w:Model K P J) (N:ℤ) (b:ℕ) (Ppos:0<P) (kp:0<w.Kx) (ku:w.Kx<1)
    (launch:w.atTime N b (b+1)=w.after (K*(2*P))) :
    w.atTime N b (horizon b K P J)=⟨0,0⟩:=by
  simpa [horizon,length,epochEdge,after,afterBlock,history] using
    epoch_trajectory w N b Ppos kp ku launch 0 (Nat.zero_le _)

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model
