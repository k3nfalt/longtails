import LongTails.Proofs.SeparableLogisticPairExtension.Fixed
import LongTails.Proofs.SeparableLogisticPairExtension.Geometry
import LongTails.Proofs.SeparableLogisticNestedPair.BurnGuards

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
open SeparableLogisticBoxInverse (odds)
open SeparableLogisticMixedBurn (Good terminal)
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

structure Matched (x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)) : Prop where
  Z : Parameters δ r v c B τ Q N b K P
  initial : Aligned (old x) δ r B N b
  eq : joint (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x=x.val

variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

lemma Matched.oldFixed :
    adjustOld δ r v B N b (old x) (oldGoal δ r v B N b x)=(old x).val :=
  funext fun i=>congrFun M.eq (.inl i)

lemma Matched.price : (u S x).cost (rate x) v=c := by
  have A:=congrFun M.eq (.inr (.inl 2))
  have kp:=(M.Z.both x).1.rates.1
  exact costAtFix kp A.symm

lemma Matched.launch :
    let k:=rate x
    let s:=(D x).stop C
    Scores.mk (k-(D x).plus*S) (k-(D x).minus*S)=s := by
  intro k s
  have p:=congrFun M.eq (.inr (.inl 0))
  have m:=congrFun M.eq (.inr (.inl 1))
  change s.p/(D x).plus=yn x 0 at p
  change s.m/(D x).minus=yn x 1 at m
  have A:=(M.Z.both x).2
  have G:=(M.Z.both x).1
  have f:=SeparableLogisticPairExtension.launch (k:=k) (by linarith only [G.start] : 0<S) (yFit x).1.1 (yFit x).2.1.1
  have yy:=(div_eq_iff (A.bp.trans_le A.ul).ne').mp p
  have zz:=(div_eq_iff (A.bp.trans_le A.vl).ne').mp m
  have eq1:k-(D x).plus*S=s.p:=by
    have f1:=f.1
    change k-(D x).plus*S=(D x).plus*yn x 0 at f1
    linarith only [f1,yy,mul_comm (yn x 0) (D x).plus]
  have eq2:k-(D x).minus*S=s.m:=by
    have f2:=f.2
    change k-(D x).minus*S=(D x).minus*yn x 1 at f2
    linarith only [f2,zz,mul_comm (yn x 1) (D x).minus]
  exact congrArg₂ Scores.mk eq1 eq2

lemma Matched.gate (p : Pivot K P J) :
    let idx:=sourceAddress b p
    let a:=Clock.oldDate b P J L C idx.1.val
    let i:=idx.2.succ.succ
    raw δ r v N b x (.old idx.1.val) i+drift δ r v B N b x a i=odds ((W x).weight p)/B := by
  intro idx a i
  have price:=M.initial.raw_pivot p
  have fix:=(atFix M.Z.scales (oldGoal δ r v B N b x) M.oldFixed).2 p
  have eq:=M.Z.oldReady x p
  change (u S x).unit (rate x)*readout δ r N v (old x) ((W x).coefficients N b idx.1.val) idx.2+
    (u S x).correction (rate x) (chartAtOld δ r v N b x idx.1.val).p (chartAtOld δ r v N b x idx.1.val).m+_ = _
  change readout δ r N v (old x) ((W x).coefficients N b idx.1.val) idx.2=prescribed δ r v N (old x) p at price
  rw [price,fix];exact eq.2.2

lemma Matched.pair (h : Fin C) (j : Fin L) (side : Bool) :
    let site:=Clock.pairDate b P J L (C-1-h.val) j side
    let i : Fin 7:=if side then 0 else 1
    raw δ r v N b x (.pair (C-1-h.val) j side) i+drift δ r v B N b x site i=
      odds ((D x).amount h j side)/B := by
  intro site i
  have fixed:=congrFun M.eq (.inr (.inr (h,j,side)))
  have t:target x h.val j.val side=x.val (.inr (.inr (h,j,side))):=by
    simp only [target,dite_eq_left (show h.val<C ∧ j.val<L from ⟨h.isLt,j.isLt⟩)]
  change pairGoal δ r v B N b x h j side=x.val _ at fixed
  rw [←t] at fixed
  have read:raw δ r v N b x (.pair (C-1-h.val) j side) i=target x h j side:=by
    have rev:C-1-(C-1-h.val)=h.val:=by have hi:=h.isLt;omega
    have eq:=(D x).entryRead h j side
    cases side
    · change ((D x).pre (C-1-(C-1-h.val)) j false).m=_
      rw [rev];exact eq
    · change ((D x).pre (C-1-(C-1-h.val)) j true).p=_
      rw [rev];exact eq
  rw [read,←fixed]
  dsimp only [pairGoal,site,i]
  ring

lemma Matched.post {s : Fin (ExpandedClock.horizon b K P J)} (late : b<s.val) (i : Fin 5) (h : Bool)
    (marked : (W x).calendarMark N b s i=.sat h) :
    Model.signedGuard h (2*(1/Q)) (readout δ r N v (old x) ((W x).coefficients N b s) i) := by
  apply raw_post M.Z.scales _ M.initial.run M.Z.pp M.initial.enter s late i h marked
  intro k q
  let p : Pivot K P J:=.core k (.pair (rankRow q) (rankFirst q))
  have eq:=(atFix M.Z.scales (oldGoal δ r v B N b x) M.oldFixed).2 p
  have a:=(abs_le.mp (M.Z.oldReady x p).1).1
  rw [←eq] at a
  have A:=tuned M.Z.scales (old x)
  let w:=(W x)
  have V:w.b/w.Kx=slope N (old x):=by
    change (w.Kx*slope N (old x))/w.Kx=slope N (old x)
    exact mul_div_cancel_left₀ _ A.kp.ne'
  change -(1/Q)≤_+(-(w.b/w.Kx)*avg (w.track k (rank (rankRow q) (rankFirst q)) 0)) at a
  rw [unrank,V] at a
  dsimp only
  simpa only [factor,model,physical,sub_eq_add_neg,neg_mul,w] using a

lemma Matched.afterGuard {j : Fin (ExpandedClock.horizon b K P J)} (late : b<j.val)
    (i : Fin 5) (side : Bool) (marked : (W x).calendarMark N b j i=.sat side) :
    Model.signedGuard side (2/H) (raw δ r v N b x (.old j.val) i.succ.succ) := by
  have g:=M.post late i side marked
  have t:=M.Z.rawTilt x j late
  have f:=(M.Z.fit x).1
  have limits:=(M.Z.both x).1.rates.2.2.2.2.2.2.1
  rw [←M.Z.calibrated] at limits
  have qp : 0<Q:=by linarith only [M.Z.scales.large]
  have small : 1/H≤1/(8*Q):=one_div_le_one_div_of_le (by positivity) limits
  have hh : 2/H=2*(1/H):=by ring
  have eq : 1/Q=8*(1/(8*Q)):=by ring
  let z:=chartAtOld δ r v N b x j
  let k:=rate x
  let U:=u S x
  let g₀:=readout δ r N v (old x) ((W x).coefficients N b j) i
  change Model.signedGuard side (2/H) (U.unit k*g₀+U.correction k z.p z.m)
  change 1/2≤U.unit k at f
  change -(1/(8*Q))≤U.correction k z.p z.m ∧ U.correction k z.p z.m≤0 at t
  cases side
  · change 2*(1/Q)≤g₀ at g
    have pos : 0≤g₀:=by linarith only [g,one_div_pos.mpr qp]
    have h:=mul_le_mul_of_nonneg_right f pos
    change 2/H≤U.unit k*g₀+U.correction k z.p z.m
    calc
      2/H ≤ 1/Q-1/(8*Q) := by rw [hh,eq]; linarith only [small,one_div_pos.mpr (show 0<8*Q by positivity)]
      _ ≤ U.unit k*g₀+U.correction k z.p z.m := by linarith only [g,t.1,h]
  · change g₀≤ -(2*(1/Q)) at g
    have neg : g₀≤0:=by linarith only [g,one_div_pos.mpr qp]
    have h:=mul_le_mul_of_nonpos_right f neg
    change U.unit k*g₀+U.correction k z.p z.m≤ -(2/H)
    calc
      _ ≤ -(1/Q) := by linarith only [g,t.2,h]
      _ ≤ -(2/H) := by rw [hh,eq]; linarith only [small,one_div_pos.mpr (show 0<8*Q by positivity)]

lemma Matched.coldPair {j : Fin (ExpandedClock.horizon b K P J)} (late : b<j.val) :
    2/H≤raw δ r v N b x (.old j.val) 0 ∧ 2/H≤raw δ r v N b x (.old j.val) 1 := by
  let w:=W x
  let m:=w.b*SeparableLogisticMixedPivots.lower w.δ P/8192
  let β:=rate x/(2*S)
  obtain ⟨G,A⟩:=M.Z.both x
  have windows:=tuned M.Z.scales (old x)
  change w.Windows τ (1/Q) at windows
  have pos : 0≤m:=by dsimp only [m]; positivity [windows.bp,windows.positive]
  have h:=oldChartBounds b windows A M.Z.jp M.Z.pp j late
    (by rw [Dates.endDate b K P J M.Z.pp M.Z.jp];exact j.isLt)
  dsimp only at h
  rw [Dates.cumulative_step,add_sub_cancel_left] at h
  obtain ⟨i,marked⟩:=activeMark w N b j
  have one:m≤w.amount (w.calendarMark N b j i):=by
    rcases marked with half|⟨p,gate⟩|fired
    · have zero:=half_zero w N b j i half
      omega
    · rw [gate];exact (Model.all_weights windows p).1
    · rw [fired];exact G.doseCap
  have nonneg (a : Fin 5) : 0≤w.amount (w.calendarMark N b j a):=by
    cases w.calendarMark N b j a with
    | half => norm_num [Model.amount]
    | sat f => cases f <;> norm_num [Model.amount]
    | gate p => exact pos.trans (Model.all_weights windows p).1
  have total:m≤Dates.total w N b j:=one.trans (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ i))
  have bigger:=mul_le_mul_of_nonneg_left total A.bp.le
  have low:=G.rates.2.2.2.2.2.1
  change 65536*(1/H)≤β*m at low
  change β*m≤β*Dates.total w N b j at bigger
  let z:=chartAtOld δ r v N b x j
  change β*Dates.total w N b j≤z.p ∧ β*Dates.total w N b j≤z.m ∧ _ at h
  change 2/H≤z.p ∧ 2/H≤z.m
  have hp:0<H:=by linarith only [M.Z.hp]
  have hh:2/H=2*(1/H):=by ring
  rw [hh]
  constructor <;> linarith only [h.1,h.2.1,low,bigger,one_div_pos.mpr hp]

lemma Matched.earlyChart {j : ℕ} (hj : j<b) :
    let z:=chartAtOld δ r v N b x (j+1)
    let k:=rate x
    let D₁:=D x
    D₁.plus≤z.p ∧ z.p≤k ∧ D₁.minus≤z.m ∧ z.m≤k := by
  intro z k D₁
  obtain ⟨G,_⟩:=M.Z.both x
  let w:=W x
  have windows:=tuned M.Z.scales (old x)
  change w.Windows τ (1/Q) at windows
  have gap:=prefixGap windows N (by linarith only [M.initial.integers]) M.initial.live M.initial.end' hj
  let a:=Dates.cumulative w N b (j+1)
  have nn:0≤a:=by
    have h:=(Dates.duration windows N b 0 (j+1)).1
    simpa [a,Dates.cumulative,Model.coefficients] using h
  have Y:=yFit x
  have pos:0<S:=by linarith only [G.start]
  have g1:=coldPrefix pos Y.1.1 G.rates.1 nn gap
  have g2:=coldPrefix pos Y.2.1.1 G.rates.1 nn gap
  have zz:z=⟨k-D₁.plus*a,k-D₁.minus*a⟩:=by
    simp only [z,chartAtOld,Nat.succ_ne_zero,ite_false,ite_eq_left (show j+1≤b by omega)]
    rfl
  rw [zz]
  exact ⟨g1.1,g1.2,g2.1,g2.2⟩

lemma Matched.earlyCorrection {j : ℕ} (hj : j<b) :
    let z:=chartAtOld δ r v N b x (j+1)
    let U:=u S x;
    -(1/(1024*v^2))≤U.correction (rate x) z.p z.m ∧ U.correction (rate x) z.p z.m≤0 := by
  intro z U
  obtain ⟨G,A⟩:=M.Z.both x
  have E:=M.earlyChart hj
  have R:=G.rates
  have T:=M.Z.tilts x
  have h:=U.cold T.1.1 T.2.1 R.1 (R.2.1.trans (by norm_num))
    ((A.bp.le.trans A.ul).trans E.1) ((A.bp.le.trans A.vl).trans E.2.2.1) E.2.1 E.2.2.2
  have mean:U.mean≤1/S:=by dsimp only [Tilt.mean,U];linarith only [T.1.2,T.2.2]
  have cap:=mul_le_mul_of_nonneg_right mean R.1.le
  have price:=R.2.2.2.2.2.2.2.2.2
  have eq:1/S*rate x=rate x/S:=by ring
  exact ⟨by linarith only [h.1,cap,price,eq],h.2⟩

omit M in
lemma Parameters.matched (Z : Parameters δ r v c B τ Q N b K P) (hn : 100000≤N) (odd : Odd N)
    (last : terminal N (Startup.integerState N b))
    (live : ∀j<b,Good N (Startup.integerState N j) ∧ ¬terminal N (Startup.integerState N j)) :
    ∃x : Box K P J L τ Q c H, Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P)
      (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x := by
  obtain ⟨x,eq⟩:=Z.fixed
  have oldEq : adjustOld δ r v B N b (old x) (oldGoal δ r v B N b x)=(old x).val :=
    funext fun i=>congrFun eq (.inl i)
  exact ⟨x,Z,⟨Z.scales,(atFix Z.scales _ oldEq).1,hn,odd,last,live,Z.kp,Z.pp⟩,eq⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family
