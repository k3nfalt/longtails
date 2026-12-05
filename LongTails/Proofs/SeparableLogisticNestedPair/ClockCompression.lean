import LongTails.Proofs.SeparableLogisticNestedPair.ExpandedVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
open SeparableLogisticPivotClock

def localTime (P J i : ℕ) := min (i/stride J) (2*P) + (i-2*pairs P J)

def compress (b P J t : ℕ) :=
  if t≤b then t else
    let q:=t-(b+1)
    (b+1)+q/width (pairs P J)*width P+localTime P J (q%width (pairs P J))

private lemma ticks (P J : ℕ) : 2*pairs P J=(2*P)*stride J := by simp [pairs,Nat.mul_assoc]
private lemma stride_pos (J : ℕ) : 0<stride J := by dsimp [stride];omega

lemma local_regular (P J r u : ℕ) (rc:r<2*P) (uc:u<stride J) :
    localTime P J (r*stride J+u)=r := by
  have ub:=Nat.mul_le_mul_right (stride J) (show r+1≤2*P from rc)
  rw [Nat.add_mul,Nat.one_mul] at ub
  have d:(r*stride J+u)/stride J=r:=by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (stride_pos J),Nat.div_eq_of_lt uc,Nat.zero_add]
  dsimp only [localTime]
  rw [d,min_eq_left rc.le,ticks,Nat.sub_eq_zero_of_le (by omega),Nat.add_zero]

lemma local_tail (P J i : ℕ) :
    localTime P J (2*pairs P J+i)=2*P+i := by
  dsimp only [localTime]
  rw [ticks,Nat.add_comm (2*P*stride J),Nat.add_mul_div_right _ _ (stride_pos J)]
  rw [min_eq_right (Nat.le_add_left _ _),Nat.add_sub_cancel]

lemma compress_epoch (b P J e i : ℕ) (hi:i≤width (pairs P J)) :
    compress b P J ((b+1)+e*width (pairs P J)+i) =
      (b+1)+e*width P+localTime P J i := by
  let W := width (pairs P J)
  have wp:0<W:=by dsimp [W,width];omega
  have general (h:i<W) : compress b P J ((b+1)+e*W+i)=(b+1)+e*width P+localTime P J i:=by
    dsimp only [compress]
    rw [ite_eq_right (by omega),show b+1+e*W+i-(b+1)=i+e*W by omega]
    change (b+1)+(i+e*W)/W*width P+localTime P J ((i+e*W)%W)=_
    rw [Nat.add_mul_div_right _ _ wp,Nat.div_eq_of_lt h,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  rcases lt_or_eq_of_le hi with h|h
  · exact general h
  · subst i
    have e0 : localTime P J W=width P:=local_tail P J 3
    rw [show b+1+e*width (pairs P J)+width (pairs P J)=b+1+(e+1)*W by change b+1+e*W+W=b+1+(e+1)*W; rw [Nat.add_mul,Nat.one_mul];omega]
    unfold compress
    rw [ite_eq_right (by omega),show b+1+(e+1)*W-(b+1)=(e+1)*W by omega]
    change (b+1)+((e+1)*W)/W*width P+localTime P J (((e+1)*W)%W)=_
    rw [Nat.mul_div_cancel _ wp,Nat.mul_mod_left,show localTime P J 0=0 by simp [localTime],Nat.add_zero,e0,Nat.add_mul,Nat.one_mul];omega

lemma compress_offset {K : ℕ} (b P J : ℕ) (k : Fin K) (i : ℕ) (hi:i≤width (pairs P J)) :
    compress b P J (offset b (pairs P J) k+i)=offset b P k+localTime P J i :=
  compress_epoch b P J _ i hi

private lemma clock_offset {P J : ℕ} (s : Fin (2*P)) (u : Fin (stride J)) :
    regularOffset (merge s u) =regularOffset s*stride J+(stride J-1-u.val) := by
  have rev:regularOffset s+s.val+1=2*P:=by dsimp [regularOffset];have:=s.isLt;omega
  have split:=congrArg (fun q=>q*stride J) rev
  simp only [Nat.add_mul,Nat.one_mul] at split
  have := u.isLt
  change 2*pairs P J-1-(s.val*stride J+u.val)=_
  rw [ticks]
  omega

lemma compress_date {K P J : ℕ} (b : ℕ) (k:Fin K) (s:Fin (2*P)) (u:Fin (stride J)) :
    compress b P J (date b k s u).val=offset b P k+regularOffset s := by
  change compress b P J (offset b _ k+regularOffset (merge s u))=_
  rw [compress_offset _ _ _ _ _ (regular_lt _).le,clock_offset,local_regular]
  · dsimp [regularOffset];have:=s.isLt;omega
  · have:=u.isLt;omega

lemma compress_date_next {K P J : ℕ} (b : ℕ) (k:Fin K) (s:Fin (2*P)) (u:Fin (stride J)) :
    compress b P J ((date b k s u).val+1)=offset b P k+regularOffset s+(if u.val=0 then 1 else 0) := by
  change compress b P J ((offset b _ k+regularOffset (merge s u))+1)=_
  rw [Nat.add_assoc,compress_offset _ _ _ _ _ (regular_lt _),clock_offset]
  change _ + localTime P J ((regularOffset s*stride J+(stride J-1-u.val))+1)=_
  rw [Nat.add_assoc (regularOffset s*stride J)]
  have sr:regularOffset s<2*P:=by dsimp [regularOffset];have:=s.isLt;omega
  have :=u.isLt
  by_cases z:u.val=0
  · rw [ite_eq_left z,z,show stride J-1-0+1=stride J by omega,←Nat.succ_mul]
    by_cases eq:regularOffset s+1=2*P
    · change (regularOffset s).succ=2*P at eq
      rw [eq,←ticks,←Nat.add_zero (2*pairs P J),local_tail];omega
    · rw [←Nat.add_zero ((regularOffset s+1)*stride J),local_regular _ _ _ _ (by omega) (stride_pos J)];omega
  · rw [ite_eq_right z,local_regular _ _ _ _ sr (by omega),Nat.add_zero]

lemma compress_early {b P J t : ℕ} (early:t≤b+1) : compress b P J t=t := by
  by_cases h : t≤b
  · simp [compress,h]
  · have eq:t=b+1:=by omega
    rw [eq];simp [compress,localTime]

lemma compression {K P J : ℕ} (N : ℤ) (b : ℕ) (s : Fin (horizon b K P J)) :
    ∃ h : compress b P J s < length b K P,
      match visitAt N b s with
      | .old x => tick N b ⟨compress b P J s,h⟩=x ∧
          compress b P J (s.val+1)=compress b P J s+1
      | .aux _ _ _ _ => compress b P J (s.val+1)=compress b P J s := by
  by_cases early:s.val≤b
  · have sc:compress b P J s=s.val:=compress_early (by omega)
    have step:compress b P J (s.val+1)=s.val+1:=compress_early (by omega)
    refine ⟨by rw [sc];dsimp [length];omega,?_⟩
    by_cases z:s.val=0
    · simp only [visitAt,tick,z,ite_true,visit]
      rw [z] at sc step
      exact ⟨by simp [sc],by simpa only [sc] using step⟩
    · simp [visitAt,tick,visit,z,early,sc,step]
  · obtain ⟨k,i,hi,addr⟩:=SeparableLogisticClockAddress.split_time s (by omega)
    by_cases regular:i<2*pairs P J
    · let t:Fin (2*pairs P J):=⟨2*pairs P J-1-i,by omega⟩
      let r:=owner t
      let u:=offsetIn t
      have eq: s=date b k r u:=by
        apply Fin.ext
        change s.val=offset b (pairs P J) k+regularOffset (merge (owner t) (offsetIn t))
        rw [merge_inv,addr]
        dsimp only [regularOffset,t];omega
      rw [eq]
      have comp:=compress_date b k r u
      have oldtime:=offset_lt (b:=b) k (regular_lt r)
      refine ⟨comp ▸ oldtime,?_⟩
      rw [located]
      by_cases zero:u.val=0
      · simp only [localVisit,dite_eq_left zero]
        constructor
        · simp only [comp,block N k _ (regular_lt r),regular_inner]
        · rw [compress_date_next,ite_eq_left zero,comp]
      · simp only [localVisit,dite_eq_right zero]
        rw [compress_date_next,ite_eq_right zero,comp,Nat.add_zero]
    · let j:=i-2*pairs P J
      have ij:i=2*pairs P J+j:=by dsimp only [j];omega
      have jk:j<3:=by dsimp only [width] at hi;omega
      have small:2*P+j<width P:=by dsimp only [width];omega
      have hcomp:compress b P J s=offset b P k+(2*P+j):=by
        rw [addr,compress_offset _ _ _ _ _ hi.le,ij,local_tail]
      refine ⟨hcomp ▸ offset_lt k small,?_⟩
      have next:compress b P J (s.val+1)=compress b P J s+1:=by
        rw [hcomp,addr,Nat.add_assoc,compress_offset _ _ _ _ _ hi,ij]
        change _ + localTime P J ((2*pairs P J+j)+1)=_
        rw [Nat.add_assoc (2*pairs P J),local_tail];omega
      have V:visitAt N b s=visit (inner (pairs P J) k i):=by
        have hh : s=(⟨offset b _ k+i,offset_lt k hi⟩ : Fin (horizon b K P J)):=Fin.ext addr
        exact hh ▸ congrArg visit (block (b:=b) N k i hi)
      rw [V]
      generalize old: tick (K:=K) (P:=P) N b ⟨compress b P J s,_⟩=x
      have oldtick:x=inner P k (2*P+j):=by
        rw [←old];simp only [hcomp,block N k _ small]
      rw [oldtick,ij]
      interval_cases j <;> simp only [Nat.add_zero,initial_at,third_at,hot_at,visit,next,and_self]

lemma compress_horizon (b K P J : ℕ) :
    compress b P J (horizon b K P J)=length b K P := by
  change compress b P J ((b+1)+K*width (pairs P J))=_
  rw [←Nat.add_zero ((b+1)+K*width (pairs P J)),compress_epoch _ _ _ _ _ (Nat.zero_le _)]
  simp [localTime,length]

lemma compress_gateDate {K P : ℕ} (J b:ℕ) (k:Fin K) (a:SeparableLogisticMixedPivots.Gate P) :
    compress b P J (gateDate J b k a) = ((slot b (k,a)).1:ℕ) := by
  cases a with
  | pair i side =>
    rw [gateDate,compress_date]
    change offset b P k+regularOffset (rank i side)=offset b P k+(location (.pair i side)).1
    congr 1
    cases side <;> dsimp [regularOffset,rank,location] <;> have:=i.isLt <;> omega
  | initial =>
    change compress b P J (offset b (pairs P J) k+2*pairs P J)=offset b P k+2*P
    rw [compress_offset _ _ _ _ _ (by dsimp [width];omega),←Nat.add_zero (2*pairs P J),local_tail,Nat.add_zero]
  | third =>
    change compress b P J (offset b (pairs P J) k+(2*pairs P J+1))=offset b P k+(2*P+1)
    rw [compress_offset _ _ _ _ _ (by dsimp [width];omega),local_tail]

end LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
