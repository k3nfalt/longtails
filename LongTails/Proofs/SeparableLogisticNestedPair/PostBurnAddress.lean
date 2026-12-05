import LongTails.Proofs.SeparableLogisticNestedPair.ProjectedCounts

namespace LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
open SeparableLogisticPivotClock
open SeparableLogisticClockAddress (stream)
variable {K P J : ℕ}

def underneath : Visit K P J → Tick K P
  | .old x => x
  | .aux k s _ _ => .pair k (rankRow s) (rankFirst s)

def post : Visit K P J → Prop
  | .old .start | .old (.burn _) => False
  | _ => True

lemma post_action (N : ℤ) (b : ℕ) (s : Fin (horizon b K P J)) (live : b<s.val) :
    post (visitAt N b s) ∧ stream (K:=K) (P:=P) N b (compress b P J s)=
      SeparableLogisticPivotActions.read N (underneath (visitAt N b s)) := by
  obtain ⟨k,i,hi,addr⟩:=SeparableLogisticClockAddress.split_time s live
  by_cases regular:i<2*pairs P J
  · let t:Fin (2*pairs P J):=⟨2*pairs P J-1-i,by omega⟩
    let r:=owner t
    let u:=offsetIn t
    have eq:s=date b k r u:=by
      apply Fin.ext
      change s.val=offset b (pairs P J) k+regularOffset (merge (owner t) (offsetIn t))
      rw [merge_inv,addr];dsimp only [regularOffset,t];omega
    rw [eq,compress_date,located]
    have h:=offset_lt (b:=b) k (regular_lt r)
    simp only [stream,dite_eq_left h,SeparableLogisticPivotActions.word,block N k _ (regular_lt r),regular_inner]
    by_cases z:u.val=0 <;> simp [localVisit,z,underneath,post]
  · let j:=i-2*pairs P J
    have ij:i=2*pairs P J+j:=by dsimp only [j];omega
    have jk:j<3:=by dsimp only [width] at hi;omega
    have small:2*P+j<width P:=by dsimp only [width];omega
    have hcomp:compress b P J s=offset b P k+(2*P+j):=by
      rw [addr,compress_offset _ _ _ _ _ hi.le,ij,local_tail]
    have V:visitAt N b s=visit (inner (pairs P J) k i):=by
      have hh : s=(⟨offset b _ k+i,offset_lt k hi⟩ : Fin (horizon b K P J)):=Fin.ext addr
      exact hh ▸ congrArg visit (block (b:=b) N k i hi)
    rw [V,hcomp,ij]
    simp only [stream,dite_eq_left (offset_lt (b:=b) k small),SeparableLogisticPivotActions.word,block N k _ small]
    interval_cases j <;> simp [initial_at,third_at,hot_at,visit,post,underneath]

end LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
