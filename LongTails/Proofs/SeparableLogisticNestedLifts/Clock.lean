import LongTails.Proofs.SeparableLogisticNestedLifts.Envelopes
import LongTails.Proofs.SeparableLogisticPairExtension.Nominal

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
noncomputable section

def edge (f:ℕ→ℕ) (K h:ℕ):=f h+h*K
def next (f:ℕ→ℕ) (K t:ℕ):=f (t/K)+t

lemma digit (h K i:ℕ) (hi:i<K) : (h*K+i)/K=h := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,Nat.zero_add]

lemma locate (f:ℕ→ℕ) {K i:ℕ} (h:ℕ) (hi:i<K) :
    next f K (h*K+i)=edge f K h+i := by simp only [next,digit h K i hi,edge];omega

lemma boundary (f:ℕ→ℕ) (K C:ℕ) (kp:0<K) : next f K (C*K)=edge f K C := by
  simpa only [Nat.add_zero] using locate f C (show 0<K from kp)

lemma gap {f:ℕ→ℕ} {d K:ℕ} (kp:0<K)
    (separated:∀h,f h+1≤f (h+1) ∧ f (h+1)≤f h+d) (i:ℕ) :
    next f K i+1≤next f K (i+1) ∧ next f K (i+1)≤next f K i+(d+1) := by
  let h:=i/K
  let j:=i%K
  have hi:j<K:=Nat.mod_lt _ kp
  have eq:h*K+j=i:=Nat.div_add_mod' i K
  have at₁:=locate f h hi
  rw [eq] at at₁
  by_cases inner:j+1<K
  · have at₂:=locate f h inner
    rw [show h*K+(j+1)=i+1 by omega] at at₂
    omega
  · have z:(h+1)*K=i+1:=by rw [Nat.succ_mul];omega
    have at₂:=boundary f K (h+1) kp
    rw [z] at at₂
    have dates:=separated h
    dsimp only [edge] at at₁ at₂
    rw [Nat.succ_mul] at at₂
    omega

structure Account (f:ℕ→ℕ) (D:Schedule) (C:ℕ) where
  old : ℕ→ℝ
  expanded : ℕ→ℝ
  weight : ∀h<C,D.weight (C-1-h)=old (f (h+1))-old (f h)
  paired : ∀h<C,∀d<2*D.length,
    expanded (edge f (2*D.length) h+d+1) = expanded (edge f (2*D.length) h+d)+
      D.amount (C-1-h) (D.length-1-d/2) (decide (d%2=1))
  ordinary : ∀h<C,∀e,f h+e<f (h+1)→
    let t:=edge f (2*D.length) h+2*D.length+e
    expanded (t+1)-expanded t=old (f h+e+1)-old (f h+e)

lemma Account.segment {f:ℕ→ℕ} {D:Schedule} {C:ℕ} (A:Account f D C) {h:ℕ} (hc:h<C)
    (e:ℕ) (fit:f h+e≤f (h+1)) :
    let t:=edge f (2*D.length) h+2*D.length
    A.expanded (t+e)-A.expanded t=A.old (f h+e)-A.old (f h) := by
  intro t
  induction e with
  | zero=>simp
  | succ e ih=>
    have s:=A.ordinary h hc e (by omega)
    change A.expanded (t+e+1)-A.expanded (t+e)=A.old (f h+e+1)-A.old (f h+e) at s
    change A.expanded (t+e+1)-A.expanded t=A.old (f h+e+1)-A.old (f h)
    linarith only [s,ih (by omega)]

def reversePayment (f:ℕ→ℕ) (C:ℕ) (s:ℕ→ℝ) (a:ℕ):=
  let j:=C-1-a
  s (f (j+1))-s (f j)

lemma Account.payment {f:ℕ→ℕ} {D:Schedule} {C:ℕ} (A:Account f D C)
    (ordered:Monotone f) {h i:ℕ} (hc:h<C) (ic:i<2*D.length) :
    let K:=2*D.length
    reversePayment (next f K) (C*K) A.expanded (h*K+i)=Envelope.fineMass D h i := by
  intro K
  let H:=C-1-h
  let j:=K-1-i
  have jt:j<K:=by dsimp only [j];change i<K at ic;omega
  have ch:H<C:=by dsimp only [H];omega
  have reverse:H+h+1=C:=by dsimp only [H];omega
  have rev:(C*K-1-(h*K+i))=H*K+j:=by
    have split:C*K=H*K+h*K+K:=by rw [←reverse,Nat.add_mul,Nat.succ_mul];ring
    rw [split]
    dsimp only [j];change i<K at ic;omega
  have Hrev:C-1-H=h:=by dsimp only [H];omega
  have idx:D.length-1-j/2=i/2:=by dsimp only [j,K];omega
  have side:decide (j%2=1)=decide (i%2=0):=by apply decide_eq_decide.mpr; dsimp only [j,K]; omega
  have pair:=A.paired H ch j jt
  change A.expanded (edge f K H+j+1)=A.expanded (edge f K H+j)+_ at pair
  rw [Hrev,idx,side] at pair
  rw [reversePayment,rev,locate f H jt]
  by_cases zero:i=0
  · have adj:j+1=K:=by dsimp only [j];change i<K at ic;omega
    rw [show H*K+j+1=(H+1)*K by rw [Nat.succ_mul];omega,boundary f K (H+1) (by omega)]
    have monot:f H≤f (H+1):=ordered (Nat.le_succ H)
    have same:=A.segment ch (f (H+1)-f H) (by omega)
    dsimp only at same
    rw [Nat.add_sub_of_le (ordered (Nat.le_succ H))] at same
    have eq:edge f K H+2*D.length+(f (H+1)-f H)=edge f K (H+1):=by
      change f H+H*K+K+(f (H+1)-f H)=f (H+1)+(H+1)*K
      rw [Nat.succ_mul];omega
    rw [eq] at same
    have w:=A.weight H ch
    rw [Hrev] at w
    rw [show edge f K H+j+1=edge f K H+2*D.length by change j+1=2*D.length at adj;omega] at pair
    simp only [Envelope.fineMass,ite_eq_left zero]
    linarith only [same,pair,w]
  · have small:j+1<K:=by dsimp only [j];change i<K at ic;omega
    rw [show H*K+j+1=H*K+(j+1) by omega,locate f H small]
    simp only [Envelope.fineMass,ite_eq_right zero,add_zero]
    rw [←Nat.add_assoc,pair];ring

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair
noncomputable section

inductive Slot where
  | early (t:ℕ)
  | proper (h d:ℕ)
  | ordinary (h e:ℕ)
deriving DecidableEq

def whereAt (f:ℕ→ℕ) (C K t:ℕ) : Slot :=
  if t<f 0 then .early t else
    let h:=Nat.findGreatest (fun j=>edge f K j≤t) (C-1)
    let d:=t-edge f K h
    if d<K then .proper h d else .ordinary h (d-K)

lemma edge_mono {f:ℕ→ℕ} (ordered:StrictMono f) (K:ℕ) : StrictMono (edge f K) := by
  intro a b ab
  exact Nat.add_lt_add_of_lt_of_le (ordered ab) (Nat.mul_le_mul_right K ab.le)

lemma at_block {f:ℕ→ℕ} {C K h t:ℕ} (ordered:StrictMono f) (hc:h<C)
    (lo:edge f K h≤t) (hi:t<edge f K (h+1)) :
    let d:=t-edge f K h
    whereAt f C K t=if d<K then .proper h d else .ordinary h (d-K) := by
  intro d
  have M:=edge_mono ordered K
  have first:f 0≤t:= (show f 0≤edge f K h by simpa [edge] using M.monotone (Nat.zero_le h)).trans lo
  have eq:Nat.findGreatest (fun j=>edge f K j≤t) (C-1)=h:=by
    apply le_antisymm _ (Nat.le_findGreatest (P:=fun j=>edge f K j≤t) (show h≤C-1 by omega) lo)
    by_contra! more
    have here:=Nat.findGreatest_spec (P:=fun j=>edge f K j≤t) (show h≤C-1 by omega) lo
    have crossed:=M.monotone (Nat.succ_le_of_lt more)
    change edge f K (h+1)≤_ at crossed
    omega
  simp [whereAt,not_lt.mpr first,eq,d]

lemma at_proper {f:ℕ→ℕ} {C K h d:ℕ} (ordered:StrictMono f) (hc:h<C) (dk:d<K) :
    whereAt f C K (edge f K h+d)=.proper h d := by
  have t:f h<f (h+1):=ordered (Nat.lt_succ_self h)
  have end':edge f K (h+1)=f (h+1)+h*K+K:=by dsimp only [edge];rw [Nat.succ_mul,Nat.add_assoc]
  have fit:edge f K h+d<edge f K (h+1):=by rw [end'];dsimp only [edge];omega
  rw [at_block ordered hc (Nat.le_add_right ..) fit]
  simp [dk]

lemma at_ordinary {f:ℕ→ℕ} {C K h:ℕ} (ordered:StrictMono f) (hc:h<C) (e:ℕ) (ec:f h+e<f (h+1)) :
    whereAt f C K (edge f K h+K+e)=.ordinary h e := by
  have addr:edge f K (h+1)=f (h+1)+h*K+K:=by dsimp only [edge];rw [Nat.succ_mul,Nat.add_assoc]
  have fit:edge f K h+K+e<edge f K (h+1):=by rw [addr];dsimp only [edge];omega
  rw [at_block ordered hc (by omega) fit]
  have diff:edge f K h+K+e-edge f K h=K+e:=by omega
  rw [diff,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def cumulative {n:ℕ} (weights:ℕ→Fin n→ℝ) : ℕ→ℝ
  | 0=>0
  | t+1=>cumulative weights t+∑i,weights t i

def extended {n:ℕ} (f:ℕ→ℕ) (C:ℕ) (D:Schedule) (w:ℕ→Fin n→ℝ) (t:ℕ) : Fin (n+2)→ℝ :=
  match whereAt f C (2*D.length) t with
  | .early j=>let a:=if j=0 then (1:ℝ)/2 else 0; join a a (w j)
  | .ordinary h e=>join 0 0 (w (f h+e))
  | .proper h d=>
    let side:=decide (d%2=1)
    let a:=D.amount (C-1-h) (D.length-1-d/2) side
    join (if side then a else 0) (if side then 0 else a) (fun _=>0)

lemma sumJoined {n:ℕ} (p m:ℝ) (v:Fin n→ℝ) : (∑i,join p m v i)=p+m+∑i,v i := by
  simp only [join,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_assoc]

def ledger {n:ℕ} (f:ℕ→ℕ) (C:ℕ) (D:Schedule) (w:ℕ→Fin n→ℝ) (ordered:StrictMono f)
    (weight:∀h<C,D.weight (C-1-h)=cumulative w (f (h+1))-cumulative w (f h)) : Account f D C where
  old:=cumulative w
  expanded:=cumulative (extended f C D w)
  weight:=weight
  paired h hc d dk:=by
    rw [cumulative]
    unfold extended
    rw [at_proper ordered hc dk,sumJoined]
    split <;> simp_all
  ordinary h hc e ec:=by
    dsimp only
    rw [cumulative,cumulative]
    have site:=at_ordinary (K:=2*D.length) ordered hc e ec
    simp only [extended,site,sumJoined,zero_add,add_sub_cancel_left]

lemma launch {n C:ℕ} {f:ℕ→ℕ} (D:Schedule) (w:ℕ→Fin n→ℝ) {t:ℕ} (tp:0<t) (tc:t≤f 0) :
    cumulative (extended f C D w) t=cumulative w t+1 := by
  induction t with
  | zero=>omega
  | succ t ih=>
    have early:t<f 0:=by omega
    have eq:whereAt f C (2*D.length) t=.early t:=by simp only [whereAt,ite_eq_left early]
    rw [cumulative,cumulative]
    change _+∑i,extended f C D w t i=(_+∑i,w t i)+1
    have incl: (∑i,extended f C D w t i)=(if t=0 then 1 else 0)+∑i,w t i:=by
      simp only [extended,eq,sumJoined]
      split <;> ring
    rw [incl]
    by_cases z:t=0
    · subst t;simp [cumulative];ring
    · rw [ite_eq_right z,ih (Nat.pos_of_ne_zero z) (by omega)];ring

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock
