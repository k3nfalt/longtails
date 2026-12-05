import LongTails.Proofs.SeparableLogisticPairExtension.Controls
import LongTails.Proofs.SeparableLogisticPairExtension.Inserted

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair
noncomputable section

def full (u : Tilt) (k : ℝ) {n : ℕ} (z : Scores) (g : Fin n→ℝ) :=
  join z.p z.m (fun i=>u.unit k*g i+u.correction k z.p z.m)

def matrix (u : Tilt) (k : ℝ) {n : ℕ} (G : Fin n→Fin n→ℝ) :=
  join (join 1 (2*k-1) (fun _ : Fin n=> -(k*u.plus))) (join (2*k-1) 1 (fun _ : Fin n=> -(k*u.minus)))
    (fun i=>join (-(k*u.plus)) (-(k*u.minus)) (fun j=>u.unit k*G i j+(1-u.unit k)))

def updateRead {n : ℕ} (A : Fin n→Fin n→ℝ) (x d : Fin n→ℝ) (i : Fin n) := x i+∑j,d j*A j i

lemma transport {n : ℕ} (u : Tilt) {k : ℝ} (ku : k<1) (G : Fin n→Fin n→ℝ)
    (z : Scores) (g d : Fin n→ℝ) (p m : ℝ) :
    let t:=∑i,d i
    let z':=Scores.mk (z.p+plusRead u k t p m) (z.m+minusRead u k t p m)
    full u k z' (updateRead G g d)=updateRead (matrix u k G) (full u k z g) (join p m d) := by
  intro t z'
  have add (e f p₀ m₀ : ℝ) : u.correction k (e+p₀) (f+m₀)=u.correction k e f+u.correction k p₀ m₀:=by
    dsimp [Tilt.correction];ring
  have corr:= score u ku t p m 0
  simp only [oldRead,mul_zero,zero_add] at corr
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun v=>?_) j) i
  · simp only [z',full,updateRead,matrix,join,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,←Finset.sum_mul]
    dsimp only [plusRead,t];ring
  · simp only [z',full,updateRead,matrix,join,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,←Finset.sum_mul]
    dsimp only [minusRead,t];ring
  · simp only [z',full,updateRead,matrix,join,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add]
    rw [←corr]
    have distribute : (∑i,d i*(u.unit k*G i v+(1-u.unit k)))=
        u.unit k*(∑i,d i*G i v)+t*(1-u.unit k):=by
      dsimp only [t]
      rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    rw [distribute];ring

lemma fire (q : ℝ) (z : Scores) (side : Bool) (w : ℝ) (u : Tilt) (k : ℝ) (rate : q=1-2*k) :
    let p:=if side then w else 0
    let m:=if side then 0 else w
    pairUpdate q z side w=⟨z.p+plusRead u k 0 p m,z.m+minusRead u k 0 p m⟩ := by
  cases z;subst q;cases side <;> simp [pairUpdate,plusRead,minusRead] <;> ring

lemma coldOld (s : Scores) (u : Tilt) (k t d : ℝ) :
    let point:=addBlock s (k*u.plus) (k*u.minus) t
    addBlock s (k*u.plus) (k*u.minus) (t-d)=
      ⟨point.p+plusRead u k d 0 0,point.m+minusRead u k d 0 0⟩ := by
  dsimp only [addBlock,plusRead,minusRead]
  congr 1 <;> ring

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

def position (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)) (t : ℕ) : ℕ × Scores :=
  let z:=site (K:=K) (P:=P) («J»:=sweepLength v) («L»:=sweepLength c) b t
  (oldIndex b P (sweepLength v) z, chart δ r v N b x z)

def unspent (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)) (h j : ℕ) :=
  let d:=schedule δ r v N b x
  let w:=model δ r v N x
  addBlock (d.stop (Dates.count K P (sweepLength v)-1-h)) d.plus d.minus
    (Dates.cumulative w N b (Dates.time b P (sweepLength v) (h+1))-Dates.cumulative w N b j)

lemma Matched.partial {h j : ℕ} (hc:h<C) (lo:Dates.time b P J h≤j) (hi:j<Dates.time b P J (h+1)) :
    chartAtOld δ r v N b x j=unspent δ r v N b x h j := by
  have first:Clock.start b P J 0 0≤Clock.start b P J 0 h:=
    (Clock.ordered b P J 0 M.Z.jp M.Z.pp).monotone (Nat.zero_le h)
  simp only [Clock.start,Dates.origin,Nat.mul_zero,Nat.add_zero] at first
  have atBlock:Clock.oldBlock b P J C j=h:=
    Clock.blockAt b P J 0 C j h M.Z.jp M.Z.pp hc (by simpa [Clock.start] using lo) (by simpa [Clock.start] using hi)
  simp only [chartAtOld,ite_eq_right (by omega : j≠0),ite_eq_right (by omega : ¬j≤b),atBlock,unspent]

lemma Matched.duringAt {h e : ℕ} (hc:h<C) (le:e≤2*L) :
    position δ r v N b x (Clock.start b P J L h+e)=
      (Dates.time b P J h,(D x).during (C-1-h) e) := by
  by_cases inside:e<2*L
  · let j:=L-1-e/2
    let side:=decide (e%2=1)
    have ij:j<L:=by dsimp only [j];omega
    have eq:2*(L-1-j)+(if side then 1 else 0)=e:=by
      dsimp only [j,side];split <;> rename_i h₀ <;> simp at h₀ <;> omega
    have phase:=Clock.pairAt b P J L C h j M.Z.jp M.Z.pp hc ij side
    dsimp only at phase
    rw [eq] at phase
    change (oldIndex b P J _,chart δ r v N b x _) = _
    simp only [site,phase,oldIndex,chart]
    change (_, (D x).pre _ _ _)=(_,if e<2*L then _ else _)
    rw [ite_eq_left inside]
    rfl
  · have eq:e=2*L:=by omega
    subst e
    have eq:=Clock.oldAt b P J L C h 0 M.Z.jp M.Z.pp hc
      (by rw [Nat.add_zero];exact (Dates.gap b P J h M.Z.jp M.Z.pp).1)
    simp only [Nat.add_zero] at eq
    change _=(_, (D x).during (C-1-h) (2*(D x).length))
    simp only [position,site,eq,chart,oldIndex,Schedule.finish,M.endChart hc]

lemma Matched.oldAt {h i : ℕ} (hc:h<C) (good:Dates.time b P J h+i≤Dates.time b P J (h+1))
    (live:Clock.start b P J L h+2*L+i<Clock.start b P J L C) :
    position δ r v N b x (Clock.start b P J L h+2*L+i)=
      (Dates.time b P J h+i,unspent δ r v N b x h (Dates.time b P J h+i)) := by
  rcases lt_or_eq_of_le good with lt|eq
  · have step:=Clock.oldAt b P J L C h i M.Z.jp M.Z.pp hc lt
    simp only [position,site,step,chart,oldIndex,M.partial hc (Nat.le_add_right ..) lt]
  · have clock:Clock.start b P J L h+2*L+i=Clock.start b P J L (h+1):=by
      dsimp only [Clock.start];rw [Nat.add_mul,Nat.one_mul];omega
    rw [clock] at live ⊢
    have next:h+1<C:=by by_contra! bad;have :=(Clock.ordered b P J L M.Z.jp M.Z.pp).monotone bad;omega
    have start:=M.duringAt (e:=0) next (Nat.zero_le _)
    have startEq: (D x).during (C-1-(h+1)) 0=(D x).stop (C-1-(h+1)+1):=(D x).start _ M.Z.lp
    rw [Nat.add_zero,startEq] at start
    rw [start,eq]
    have rev:C-1-(h+1)+1=C-1-h:=by omega
    simp only [unspent,sub_self,addBlock,mul_zero,add_zero,rev]

def startupChart (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)) (t : ℕ) : Scores :=
  if t=0 then ⟨0,0⟩ else
    let d:=schedule δ r v N b x
    let a:=Dates.cumulative (model δ r v N x) N b t
    ⟨rate x-d.plus*a,rate x-d.minus*a⟩

lemma Matched.prefixAt {t : ℕ} (early:t≤b+1) :
    position δ r v N b x t=(t,startupChart δ r v N b x t) := by
  rcases lt_or_eq_of_le early with lt|eq
  · simp only [position,site,Clock.phase,ite_eq_left lt,oldIndex,chart,chartAtOld,startupChart,ite_eq_left
      (show t≤b by omega)]
  · subst t
    have cnt:0<C:=by dsimp only [Dates.count];positivity [M.Z.kp,M.Z.pp,M.Z.jp]
    have first:=M.duringAt (h:=0) (e:=0) cnt (Nat.zero_le _)
    have startEq:(D x).during (C-1-0) 0=(D x).stop (C-1-0+1):=(D x).start _ M.Z.lp
    rw [startEq] at first
    simp only [Clock.start,Dates.origin,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,show C-1+1=C by omega] at first
    rw [first,←M.launch]
    have done:=terminalMass (W x) N (by linarith only [M.initial.integers]) M.initial.live M.initial.end'
    simp only [startupChart,Nat.succ_ne_zero,ite_false,done]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

def scan (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c))
    (a : ℕ × Scores) :=
  full (u (launchMass N) x) (rate x) a.2
    (readout δ r N v (old x) ((model δ r v N x).coefficients N b a.1))

lemma Matched.oldStep (j : ℕ) (z z' : Scores) (d₀ : ℝ)
    (transition : z'=⟨z.p+plusRead (u S x) (rate x) (Dates.total (W x) N b j) d₀ d₀,
      z.m+minusRead (u S x) (rate x) (Dates.total (W x) N b j) d₀ d₀⟩) :
    scan δ r v N b x (j+1,z')=updateRead (grams δ r v N x) (scan δ r v N b x (j,z))
      (join d₀ d₀ (fun i=>(W x).amount ((W x).calendarMark N b j i))) := by
  let w:=W x
  let f:=projected δ r (old x)
  let g:=readout δ r N v (old x)
  let G:=gramAt δ r N v (old x)
  let dose:=fun i=>w.amount (w.calendarMark N b j i)
  have S₁:=M.Z.scales
  have box:=(gateFit (old x) S₁.time.noise.le).core
  have fm : 0≤f.m:=S₁.core.pos.le.trans (S₁.core.bounds box.1 box.2.1).1.m_range.1
  have fs : 0≤f.s:=by
    have lo:=(S₁.core.bounds box.1 box.2.1).2.1
    change 46/100≤f.s*((N:ℝ)/2) at lo
    exact (pos_of_mul_pos_left (by linarith only [lo] : 0<f.s*((N:ℝ)/2)) (by linarith only [S₁.size])).le
  have W₀:=tuned S₁ (old x)
  have gain:= (physicalPrice S₁.core S₁.size S₁.separated S₁.time.noise.le (old x)).2.2.2.2
  have inc : g (w.coefficients N b (j+1))=updateRead G (g (w.coefficients N b j)) dose :=
    funext fun i=>FiveGram.increments W₀.kp (W₀.ku.trans_lt (by norm_num)) gain fm fs _ dose i
  have ku:rate x<1:=(M.Z.both x).1.rates.2.1.trans_lt (by norm_num)
  change full _ _ z' (g (w.coefficients N b (j+1)))=_
  rw [inc,transition]
  exact transport _ ku G z (g (w.coefficients N b j)) dose d₀ d₀

lemma Matched.newStep (j : ℕ) (z : Scores) (side : Bool) (a : ℝ) :
    scan δ r v N b x (j,pairUpdate (D x).rate z side a)=updateRead (grams δ r v N x)
      (scan δ r v N b x (j,z)) (join (if side then a else 0) (if side then 0 else a) (fun _=>0)) := by
  let G:=gramAt δ r N v (old x)
  let g:=readout δ r N v (old x) ((W x).coefficients N b j)
  have ku:rate x<1:=(M.Z.both x).1.rates.2.1.trans_lt (by norm_num)
  have zero:updateRead G g (fun _=>0)=g:=by funext i;simp [updateRead]
  have step:=transport (u S x) ku G z g (fun _=>0) (if side then a else 0) (if side then 0 else a)
  dsimp only at step
  rw [zero,Finset.sum_const_zero] at step
  have shot:=fire (D x).rate z side a (u S x) (rate x) rfl
  dsimp only at shot
  change full _ _ (pairUpdate _ z side a) g=_
  rw [shot]
  exact step

omit M in
lemma prefixStep (j : ℕ) :
    let s:=startupChart δ r v N b x j
    let d:=if j=0 then (1:ℝ)/2 else 0
    let t:=Dates.total (W x) N b j
    startupChart δ r v N b x (j+1)=
      ⟨s.p+plusRead (u S x) (rate x) t d d,s.m+minusRead (u S x) (rate x) t d d⟩ := by
  intro s d t
  have step:=Dates.cumulative_step (W x) N b j
  cases j with
  | zero =>
    have z:Dates.cumulative (W x) N b 0=0:=by simp [Dates.cumulative,Model.coefficients]
    rw [z,zero_add] at step
    simp only [s,d,startupChart,ite_true,Nat.succ_ne_zero,ite_false,step,plusRead,minusRead,schedule,
      zero_add,t]
    congr 1 <;> ring
  | succ j =>
    simp only [s,d,startupChart,Nat.succ_ne_zero,ite_false,step,plusRead,minusRead,schedule,t]
    congr 1 <;> ring

omit M in
lemma unspentStep (h j : ℕ) :
    let s:=unspent δ r v N b x h j
    let t:=Dates.total (W x) N b j
    unspent δ r v N b x h (j+1)=⟨s.p+plusRead (u S x) (rate x) t 0 0,
      s.m+minusRead (u S x) (rate x) t 0 0⟩ := by
  intro s t
  simp only [unspent,Dates.cumulative_step]
  have eq (a b c:ℝ):a-(b+c)=(a-b)-c:=by ring
  rw [eq]
  exact coldOld _ _ _ _ _

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

local notation "at₀" => (site (K:=K) (P:=P) («J»:=J) («L»:=L) b)
local notation "pos₀" => (position δ r v N b x)
local notation "scan₀" => (scan δ r v N b x)
local notation "read₀" => (raw δ r v N b x)
local notation "dose₀" => (dwell δ r v N b x)

lemma Matched.nominal (t : ℕ) (live : t+1<Clock.start b P J L C) :
    read₀ (at₀ (t+1))=updateRead (grams δ r v N x) (read₀ (at₀ t)) (dose₀ (at₀ t)) := by
  change scan₀ (pos₀ (t+1))=updateRead _ (scan₀ (pos₀ t)) _
  by_cases early:t<b+1
  · rw [M.prefixAt (by omega : t+1≤b+1),M.prefixAt early.le]
    have phase:at₀ t=.old t:=by simp only [site,Clock.phase,ite_eq_left early]
    rw [phase]
    exact M.oldStep t _ _ _ (prefixStep (x:=x) (δ:=δ) (r:=r) (N:=N) (b:=b) t)
  let h:=Clock.block b P J L C t
  let a:=Clock.start b P J L h
  let e:=t-a
  let j:=Dates.time b P J h
  have look:=Clock.whereBlock b P J L C t (by omega) (by omega)
  change h<C ∧ a≤t ∧ t<Clock.start b P J L (h+1) at look
  have eq:a+e=t:=Nat.add_sub_of_le look.2.1
  by_cases pair:e<2*L
  · let i:=L-1-e/2
    let side:=decide (e%2=1)
    have phase:at₀ t=.pair h i side:=by
      simp only [site,Clock.phase,ite_eq_right early]
      change (if e<2*L then _ else _)=_
      rw [ite_eq_left pair]
    have p:=M.duringAt look.1 pair.le
    have q:=M.duringAt look.1 (show e+1≤2*L by omega)
    change pos₀ (a+e)=_ at p
    change pos₀ (a+(e+1))=_ at q
    rw [eq] at p
    rw [←Nat.add_assoc,eq] at q
    rw [p,q,phase,←(D x).advance (C-1-h) e pair]
    exact M.newStep j _ side _
  · let i:=e-2*L
    have date:a+2*L+i=t:=by dsimp only [i];omega
    have till:t<Clock.start b P J L (h+1):=look.2.2
    have old:j+i<Dates.time b P J (h+1):=by
      have next:Clock.start b P J L (h+1)=Dates.time b P J (h+1)+h*(2*L)+2*L:=by
        rw [Clock.start,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      rw [next] at till
      dsimp only [a,Clock.start] at date
      dsimp only [j];omega
    have phase:=Clock.oldAt b P J L C h i M.Z.jp M.Z.pp look.1 old
    change at₀ (a+2*L+i)=.old (j+i) at phase
    rw [date] at phase
    have p:=M.oldAt look.1 old.le (show a+2*L+i<Clock.start b P J L C by omega)
    have q:=M.oldAt (i:=i+1) look.1 (show j+(i+1)≤Dates.time b P J (h+1) by omega)
      (show a+2*L+(i+1)<Clock.start b P J L C by omega)
    change pos₀ (a+2*L+i)=(j+i,_) at p
    change pos₀ (a+2*L+(i+1))=(j+(i+1),_) at q
    rw [date] at p
    rw [←Nat.add_assoc,date] at q
    rw [p,q,phase,←Nat.add_assoc j i 1]
    have nz:j+i≠0:=by
      have low:Clock.start b P J 0 0≤Clock.start b P J 0 h:=
        (Clock.ordered b P J 0 M.Z.jp M.Z.pp).monotone (Nat.zero_le h)
      simp only [Clock.start,Dates.origin,Nat.mul_zero,Nat.add_zero] at low
      change b+1≤j at low
      omega
    change _=updateRead _ _ (join (if j+i=0 then 1/2 else 0) (if j+i=0 then 1/2 else 0) _)
    rw [ite_eq_right nz]
    exact M.oldStep (j+i) _ _ 0 (unspentStep (x:=x) (δ:=δ) (r:=r) (N:=N) (b:=b) h (j+i))

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family
