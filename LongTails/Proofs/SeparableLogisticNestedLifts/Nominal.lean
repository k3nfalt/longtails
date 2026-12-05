import LongTails.Proofs.SeparableLogisticNestedLifts.Clock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair
noncomputable section

def orbit {n:ℕ} (G:Fin n→Fin n→ℝ) (w:ℕ→Fin n→ℝ) : ℕ→Fin n→ℝ
  | 0=>0
  | t+1=>updateRead G (orbit G w t) (w t)

structure Layer (f:ℕ→ℕ) (C:ℕ) (D:Schedule) {n:ℕ} (w:ℕ→Fin n→ℝ) (u:Tilt) (k:ℝ) : Prop where
  mono : StrictMono f
  pos : 0<f 0
  length : 0<D.length
  contract : k<1
  rate : D.rate=1-2*k
  plus : D.plus=k*u.plus
  minus : D.minus=k*u.minus
  weight : ∀h<C,D.weight (C-1-h)=cumulative w (f (h+1))-cumulative w (f h)
  land : D.stop C=⟨k-D.plus*cumulative w (f 0),k-D.minus*cumulative w (f 0)⟩

variable {f:ℕ→ℕ} {C:ℕ} {D:Schedule} {n:ℕ} {w:ℕ→Fin n→ℝ} {u:Tilt} {k:ℝ}
variable (A:Layer f C D w u k) (G:Fin n→Fin n→ℝ)
local notation "K" => 2*D.length
local notation "raw" => orbit (matrix u k G) (extended f C D w)
local notation "old" => orbit G w

include A

def initial (D:Schedule) (k:ℝ) {n:ℕ} (w:ℕ→Fin n→ℝ) (t:ℕ) : Scores :=
  if t=0 then ⟨0,0⟩ else ⟨k-D.plus*cumulative w t,k-D.minus*cumulative w t⟩

lemma Layer.early (t:ℕ) (fit:t≤f 0) : raw t=full u k (initial D k w t) (old t) := by
  induction t with
  | zero=>
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun v=>?_) j) i
    · rfl
    · rfl
    · change 0=u.unit k*0+u.correction k 0 0
      simp [Tilt.correction]
  | succ t ih=>
    have site:whereAt f C K t=.early t:=by simp only [whereAt,ite_eq_left (show t<f 0 by omega)]
    let p:=if t=0 then (1:ℝ)/2 else 0
    let z:=initial D k w t
    have move:=transport u A.contract G z (old t) (w t) p p
    have eq:initial D k w (t+1)=
        ⟨z.p+plusRead u k (∑i,w t i) p p,z.m+minusRead u k (∑i,w t i) p p⟩:=by
      unfold initial
      rw [ite_eq_right (show t+1≠0 by omega)]
      dsimp only [z,initial,cumulative,plusRead,minusRead,p]
      rw [A.plus,A.minus]
      by_cases zero:t=0
      · subst t;simp [cumulative];constructor <;> ring
      · simp only [ite_eq_right zero];congr 1 <;> ring
    change updateRead _ (raw t) (extended f C D w t)=full _ _ _ (updateRead _ _ _)
    rw [ih (by omega),eq]
    change updateRead _ (full u k z (old t)) _=_
    rw [move]
    simp only [extended,site,p]

lemma Layer.paired {h:ℕ} (hc:h<C)
    (enter:raw (edge f K h)=full u k (D.during (C-1-h) 0) (old (f h))) (d:ℕ) (dk:d≤K) :
    raw (edge f K h+d)=full u k (D.during (C-1-h) d) (old (f h)) := by
  induction d with
  | zero=>exact enter
  | succ d ih=>
    let z:=D.during (C-1-h) d
    let side:=decide (d%2=1)
    let a:=D.amount (C-1-h) (D.length-1-d/2) side
    let p:=if side then a else 0
    let m:=if side then 0 else a
    have site:=at_proper A.mono hc (show d<K by omega)
    have move:=transport u A.contract G z (old (f h)) (fun _=>0) p m
    simp only [Finset.sum_const_zero] at move
    have no:updateRead G (old (f h)) (fun _=>0)=old (f h):=by funext i;simp [updateRead]
    rw [no] at move
    have fire':=fire D.rate z side a u k A.rate
    have advance:=D.advance (C-1-h) d (show d<K by omega)
    change pairUpdate D.rate z side a=_ at advance fire'
    change raw ((edge f K h+d)+1)=_
    rw [orbit,ih (by omega),←advance,fire',move]
    simp only [extended,site]
    rfl

def leftover {n:ℕ} (f:ℕ→ℕ) (C:ℕ) (D:Schedule) (w:ℕ→Fin n→ℝ) (h e:ℕ) :=
  addBlock (D.stop (C-1-h)) D.plus D.minus (cumulative w (f (h+1))-cumulative w (f h+e))

lemma Layer.ordinary {h:ℕ} (hc:h<C)
    (enter:raw (edge f K h+K)=full u k (D.endOfSweep (C-1-h)) (old (f h))) (e:ℕ) (ec:f h+e≤f (h+1)) :
    raw (edge f K h+K+e)=full u k (leftover f C D w h e) (old (f h+e)) := by
  induction e with
  | zero=>
    simp only [Nat.add_zero,leftover,←A.weight h hc]
    exact enter
  | succ e ih=>
    have site:=at_ordinary («K»:=K) A.mono hc e (show f h+e<f (h+1) by omega)
    let z:=leftover f C D w h e
    let d:=w (f h+e)
    let t:=∑i,d i
    have move:=transport u A.contract G z (old (f h+e)) d 0 0
    have growth:=coldOld (D.stop (C-1-h)) u k (cumulative w (f (h+1))-cumulative w (f h+e)) t
    rw [←A.plus,←A.minus] at growth
    have eq:leftover f C D w h (e+1)=⟨z.p+plusRead u k t 0 0,z.m+minusRead u k t 0 0⟩:=by
      change addBlock _ _ _ _ = ⟨z.p+plusRead u k t 0 0,z.m+minusRead u k t 0 0⟩ at growth
      rw [←growth]
      unfold leftover
      rw [←Nat.add_assoc,cumulative]
      congr 1
      dsimp [t,d];ring
    change raw ((edge f K h+K+e)+1)=full u k _ (old ((f h+e)+1))
    rw [orbit,ih (by omega),eq,orbit,move]
    simp only [extended,site]
    rfl

lemma Layer.enter (h:ℕ) (hc:h≤C) :
    raw (edge f K h)=full u k (D.stop (C-h)) (old (f h)) := by
  induction h with
  | zero=>
    simp only [edge,Nat.zero_mul,Nat.add_zero,Nat.sub_zero]
    rw [A.early G (f 0) le_rfl,initial,ite_eq_right A.pos.ne',A.land]
  | succ h ih=>
    have lt:h<C:=by omega
    have start:raw (edge f K h)=full u k (D.during (C-1-h) 0) (old (f h)):=by
      rw [D.start _ A.length,show C-1-h+1=C-h by omega,ih (by omega)]
    have eq:=A.paired G lt start K le_rfl
    rw [D.finish] at eq
    have monot:f h≤f (h+1):=(A.mono (Nat.lt_succ_self h)).le
    have out:=A.ordinary G lt eq (f (h+1)-f h) (by omega)
    unfold leftover at out
    rw [Nat.add_sub_of_le monot,sub_self] at out
    simp only [addBlock,mul_zero,add_zero] at out
    have addr:edge f K h+K+(f (h+1)-f h)=edge f K (h+1):=by dsimp only [edge];rw [Nat.succ_mul h (2*D.length)];omega
    rw [addr] at out
    simpa only [Nat.sub_sub,Nat.add_comm] using out

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair
noncomputable section

variable {f:ℕ→ℕ} {C:ℕ} {D:Schedule} {n:ℕ} {w:ℕ→Fin n→ℝ} {u:Tilt} {k:ℝ}
variable (A:Layer f C D w u k) (G:Fin n→Fin n→ℝ)
local notation "K" => 2*D.length
local notation "raw" => orbit (matrix u k G) (extended f C D w)
local notation "old" => orbit G w
include A

lemma Layer.readPair {h d:ℕ} (hc:h<C) (fit:d≤K) :
    raw (edge f K h+d)=full u k (D.during (C-1-h) d) (old (f h)) := by
  apply A.paired G hc _ _ fit
  rw [D.start _ A.length,show C-1-h+1=C-h by omega,A.enter G _ hc.le]

lemma Layer.readOld {h e:ℕ} (hc:h<C) (fit:f h+e≤f (h+1)) :
    raw (edge f K h+K+e)=full u k (leftover f C D w h e) (old (f h+e)) := by
  apply A.ordinary G hc _ _ fit
  rw [A.readPair G hc (le_refl K),D.finish]

def oldBlock (f:ℕ→ℕ) (C t:ℕ):=Nat.findGreatest (fun j=>f j≤t) (C-1)

omit A in
lemma group {f:ℕ→ℕ} {C j:ℕ} (lo:f 0≤j) (hi:j<f C) :
    let h:=oldBlock f C j
    h<C ∧ f h≤j ∧ j<f (h+1) := by
  intro h
  have small:h≤C-1:=Nat.findGreatest_le _
  have cp:0<C:=by
    cases C with
    | zero=>omega
    | succ C=>omega
  have mem:f h≤j:=Nat.findGreatest_spec (P:=fun i=>f i≤j) (Nat.zero_le _) lo
  refine ⟨by omega,mem,?_⟩
  by_contra! later
  by_cases last:h+1=C
  · rw [last] at later;omega
  · have more:h+1≤h:=Nat.le_findGreatest (P:=fun i=>f i≤j) (show h+1≤C-1 by omega) later
    omega

def stamp (f:ℕ→ℕ) (C width j:ℕ):=if j<f 0 then j else j+(oldBlock f C j+1)*width

def oldState {n:ℕ} (f:ℕ→ℕ) (C:ℕ) (D:Schedule) (k:ℝ) (w:ℕ→Fin n→ℝ) (j:ℕ):=
  if j<f 0 then initial D k w j else
    let h:=oldBlock f C j
    leftover f C D w h (j-f h)

lemma Layer.stamped {j:ℕ} (live:j<f C) :
    raw (stamp f C K j)=full u k (oldState f C D k w j) (old j) ∧ stamp f C K j<edge f K C := by
  by_cases early:j<f 0
  · simp only [stamp,oldState,ite_eq_left early]
    exact ⟨A.early G _ early.le,(Nat.lt_of_lt_of_le live (Nat.le_add_right ..))⟩
  · let h:=oldBlock f C j
    have P:=group (Nat.le_of_not_lt early) live
    change h<C ∧ f h≤j ∧ j<f (h+1) at P
    let e:=j-f h
    have addr:f h+e=j:=Nat.add_sub_of_le P.2.1
    have at':=A.readOld G P.1 (show f h+e≤f (h+1) by omega)
    rw [addr] at at'
    have shift:edge f K h+K+e=j+(h+1)*K:=by
      dsimp only [edge];rw [Nat.succ_mul h K];omega
    rw [shift] at at'
    simp only [stamp,oldState,ite_eq_right early]
    have upper:j+(h+1)*K<edge f K (h+1):=Nat.add_lt_add_right P.2.2 _
    exact ⟨at',upper.trans_le ((edge_mono A.mono K).monotone P.1)⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair
noncomputable section

lemma distortion {u:Tilt} {k s:ℝ} (up:0≤u.plus) (um:0≤u.minus)
    (kp:0≤k) (ku:k≤1/2) (cost:u.mean≤s) :
    0≤1-u.unit k ∧ 1-u.unit k≤2*k*s^2 := by
  have sk:=u.balance up um
  have mp:0≤u.mean:=(abs_nonneg _).trans sk
  have dp:0<1-k:=by linarith only [ku]
  have s₁:u.skew^2≤u.mean^2:=sq_le_sq' (abs_le.mp sk).1 (abs_le.mp sk).2
  have s₂:u.mean^2≤s^2:=pow_le_pow_left₀ mp cost 2
  have a:k^2*u.skew^2/(1-k)≤k*u.mean^2:=by
    apply (div_le_iff₀ dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left s₁ (sq_nonneg k),mul_le_mul_of_nonneg_right ku (mul_nonneg kp (sq_nonneg u.mean))]
  dsimp only [Tilt.unit]
  constructor
  · linarith only [mul_nonneg kp (sq_nonneg u.mean),div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg u.skew)) dp.le]
  · nlinarith only [a,mul_le_mul_of_nonneg_left s₂ kp]

lemma preserve_angle {g b a:ℝ} (gn:g≤ -b) (bu:b≤1) (ap:0≤a) (au:a≤1) (small:4*(1-a)≤b) :
    a*g+(1-a)≤ -(b/2) := by
  nlinarith only [mul_le_mul_of_nonneg_left gn ap,mul_le_mul_of_nonneg_right bu (sub_nonneg.mpr au),small]

lemma accumulated_guard {m:ℕ} {G:Fin m→Fin m→ℝ} {raw d:ℕ→Fin m→ℝ} {i:Fin m}
    {first count:ℕ} {β slack δ:ℝ} (bp:0≤β)
    (flow:∀s<count,raw (first+s+1) i=updateRead G (raw (first+s)) (d (first+s)) i)
    (nn:∀s<count,∀a,0≤d (first+s) a)
    (neg:∀s<count,∀a,0<d (first+s) a→G a i≤ -β)
    (floor: -δ≤raw (first+count) i) {s:ℕ} (sc:s<count)
    (paid:slack+δ≤β*∑a,d (first+s) a) :
    slack≤raw (first+s) i := by
  have step (j:ℕ) (jc:j<count):raw (first+j+1) i≤raw (first+j) i-β*∑a,d (first+j) a:=by
    rw [flow j jc]
    unfold updateRead
    have costs (a:Fin m):d (first+j) a*G a i≤d (first+j) a*(-β):=by
      rcases (nn j jc a).eq_or_lt with z|pos
      · simp [←z]
      · exact mul_le_mul_of_nonneg_left (neg j jc a pos) pos.le
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>costs a)
    rw [←Finset.sum_mul] at sum
    linarith only [sum,show (∑a,d (first+j) a)*-β= -(β*∑a,d (first+j) a) by ring]
  have mono (j:ℕ) (jc:j<count):raw (first+j+1) i≤raw (first+j) i:=by
    have total:=Finset.sum_nonneg (s:=Finset.univ) (fun a _=>nn j jc a)
    linarith only [step j jc,mul_nonneg bp total]
  have tail (v:ℕ) (fit:s+1+v≤count):raw (first+(s+1+v)) i≤raw (first+s+1) i:=by
    induction v with
    | zero=>exact le_rfl
    | succ v ih=>exact (mono (s+1+v) (by omega)).trans (ih (by omega))
  have bound:=tail (count-(s+1)) (by omega)
  rw [Nat.add_sub_of_le sc] at bound
  linarith only [bound,floor,step s sc,paid]

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair
noncomputable section

lemma baseMass {K P J:ℕ} (w:Model K P J) (N:ℤ) (b j:ℕ) :
    cumulative (fun t i=>w.amount (w.calendarMark N b t i)) j=Dates.cumulative w N b j := by
  induction j with
  | zero=>simp [cumulative,Dates.cumulative,Model.coefficients]
  | succ j ih=>rw [cumulative,Dates.cumulative_step,ih];rfl

lemma next_order {f:ℕ→ℕ} {K d:ℕ} (kp:0<K) (gaps:∀h,f h+1≤f (h+1) ∧ f (h+1)≤f h+d) :
    StrictMono (next f K) :=strictMono_nat_of_lt_succ fun i=>(gap kp gaps i).1

lemma Layer.originalAt {f:ℕ→ℕ} {C:ℕ} {D:Schedule} {n:ℕ} {w:ℕ→Fin n→ℝ} {u:Tilt} {k:ℝ}
    (A:Layer f C D w u k) (G:Fin n→Fin n→ℝ) {h:ℕ} (hc:h<C) :
    orbit (matrix u k G) (extended f C D w) (edge f (2*D.length) h+2*D.length)=
      full u k (D.endOfSweep (C-1-h)) (orbit G w (f h)) := by
  rw [A.readPair G hc (le_refl _),D.finish]

lemma nativeRead {f:ℕ→ℕ} {C n:ℕ} {D E:Schedule} {w:ℕ→Fin n→ℝ}
    {u v:Tilt} {k l:ℝ} (A:Layer f C D w u k)
    (B:Layer (next f (2*D.length)) (C*(2*D.length)) E (extended f C D w) v l)
    (G:Fin n→Fin n→ℝ) {h i:ℕ} (hc:h<C) (ic:i<2*D.length) :
    let K:=2*D.length
    let L:=2*E.length
    let F:=next f K
    let a:=h*K+i
    let idx:=if i%2=1 then (0:Fin (n+2)) else 1
    let t:=edge F L a+L
    let z:=E.endOfSweep (C*K-1-a)
    let old:=orbit (matrix v l (matrix u k G)) (extended F (C*K) E (extended f C D w)) t
    old idx.succ.succ=v.unit l*(if i%2=1 then D.left (C-1-h) (D.length-1-i/2)
      else D.right (C-1-h) (D.length-1-i/2))+v.correction l z.p z.m := by
  intro K L F a idx t z old
  have fit:a<C*K:=by
    have A':=Nat.mul_le_mul_right K (show h+1≤C by omega)
    rw [Nat.succ_mul h K] at A'
    dsimp only [a]
    change i<K at ic
    omega
  have outer:=B.originalAt (matrix u k G) fit
  have inner:=A.readPair G hc ic.le
  change orbit (matrix u k G) (extended f C D w) (edge f K h+i)=_ at inner
  have at':F a=edge f K h+i:=locate f h ic
  change orbit _ _ t=full v l z (orbit _ _ (F a)) at outer
  change (orbit _ _ t) idx.succ.succ=_
  rw [outer,at',inner]
  change v.unit l*((join (D.during (C-1-h) i).p (D.during (C-1-h) i).m _) idx)+_=_
  simp only [Schedule.during,ite_eq_left ic,idx]
  by_cases side:i%2=1
  · simp only [ite_eq_left side,decide_eq_true side,join,Fin.cons_zero]
    rw [show (D.pre (C-1-h) (D.length-1-i/2) true).p=D.left (C-1-h) (D.length-1-i/2) from D.entryRead (C-1-h) (D.length-1-i/2) true]
  · simp only [ite_eq_right side,decide_eq_false side,join]
    rw [show (D.pre (C-1-h) (D.length-1-i/2) false).m=D.right (C-1-h) (D.length-1-i/2) from D.entryRead (C-1-h) (D.length-1-i/2) false]
    rfl

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
noncomputable section

lemma next_contact_guard {m:ℕ} {G:Fin m→Fin m→ℝ} {raw d:ℕ→Fin m→ℝ} {i:Fin m}
    {t T:ℕ} (live:t<T) {β δ slack:ℝ} (bp:0≤β)
    (flow:∀s<T,raw (s+1) i=updateRead G (raw s) (d s) i)
    (nn:∀s<T,∀a,0≤d s a) (neg:∀a,a≠i→G a i≤ -β)
    (terminal: -δ≤raw T i) (contact:∀s<T,0<d s i→ -δ≤raw s i)
    (off:d t i=0) (paid:slack+δ≤β*∑a,d t a):slack≤raw t i:=by
  have ex:∃b:ℕ,t≤b ∧ (b=T ∨ (b<T ∧ 0<d b i)):=⟨T,live.le,Or.inl rfl⟩
  let b:=Nat.find ex
  have spec:t≤b ∧ (b=T ∨ (b<T ∧ 0<d b i)):=Nat.find_spec ex
  have last:b≤T:=by rcases spec.2 with h|h <;> omega
  have future:t<b:=by
    by_contra! w
    have s:b=t:=by omega
    rcases spec.2 with h|h
    · omega
    · rw [s,off] at h;linarith only [h.2]
  have floor: -δ≤raw b i:=by
    rcases spec.2 with h|h
    · rw [h];exact terminal
    · exact contact _ h.1 h.2
  have empty (s:ℕ) (ts:t≤s) (sb:s<b):d s i=0:=by
    have ns:=Nat.find_min ex sb
    change ¬(t≤s ∧ (s=T ∨ (s<T ∧ 0<d s i))) at ns
    exact le_antisymm (le_of_not_gt (fun h=>ns ⟨ts,Or.inr ⟨by omega,h⟩⟩)) (nn _ (by omega) i)
  have w:=accumulated_guard (first:=t) (count:=b-t) bp
    (fun s h=>flow _ (by omega)) (fun s h=>nn _ (by omega))
    (fun s h a pos=>neg a (by intro eq;subst a;rw [empty _ (by omega) (by omega)] at pos;exact lt_irrefl _ pos))
    (show -δ≤raw (t+(b-t)) i by rwa [Nat.add_sub_of_le spec.1])
    (s:=0) (by omega) (by simpa only [Nat.add_zero] using paid)
  simpa only [Nat.add_zero] using w

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock
