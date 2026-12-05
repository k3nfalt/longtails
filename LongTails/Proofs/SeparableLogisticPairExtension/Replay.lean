import LongTails.Proofs.SeparableLogisticPairExtension.Inserted
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedDoses
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPin
import LongTails.Proofs.SeparableLogisticPairExtension.Nominal
import LongTails.Proofs.SeparableLogisticPairExtension.Clock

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

def Agreement (B d w z : ℝ) : Option Bool → Prop
  | none=>w=Real.sigmoid (-(B*z))
  | some h=>w=(if h then 1 else 0) ∧ Model.signedGuard h d z

omit M in
lemma guarded {d z e : ℝ} (h : Bool) (raw : Model.signedGuard h (2*d) z) (small : |e|≤d) :
    Model.signedGuard h d (z+e) := by
  obtain ⟨l,r⟩:=abs_le.mp small
  cases h <;> simp only [Model.signedGuard,Bool.false_eq_true,ite_true,ite_false] at raw ⊢ <;> linarith

lemma Matched.error {t : ℕ} (live:t≤Clock.start b P J L C) (i:Fin 7) :
    |drift δ r v B N b x t i|≤1/H := by
  apply (M.Z.ghostBound x live i).trans
  have hp:1≤H:=by linarith only [M.Z.hp]
  exact one_div_le_one_div_of_le (by linarith only [hp]) (by linarith only [ThermalResolution.above hp M.Z.heat,M.Z.posB])

omit M in
lemma origin (i : Fin 7) : raw δ r v N b x (.old 0) i=0 := by
  have oldZero (s:Fin 5):readout δ r N v (old x) 0 s=0:=by
    fin_cases s <;> simp [readout,FiveGram.score,FiveGram.coreReads,FiveGram.meanRaw,FiveGram.fastRaw]
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun s=>?_) j) i
  simp only [raw,chart,oldIndex,chartAtOld,ite_true,Model.coefficients,join,Fin.cons_succ,oldZero,
    Tilt.correction,zero_div,mul_zero,sub_self,add_zero]

omit M in
lemma smallOrigin (i:Fin 7) : Agreement B (1/H) (1/2)
    (raw δ r v N b x (.old 0) i+drift δ r v B N b x 0 i) none := by
  change _=_
  rw [origin]
  change 1/2=Real.sigmoid (-(B*(0+0)))
  simp [one_div]

lemma Matched.oldAgreement (s : Fin (ExpandedClock.horizon b K P J)) (i:Fin 7) :
    let t:=Clock.oldDate b P J L C s.val
    Agreement B (1/H) (dwell δ r v N b x (.old s.val) i)
      (raw δ r v N b x (.old s.val) i+drift δ r v B N b x t i)
      (tagged (K:=K) (P:=P) («J»:=J) N b (.old s.val) i) := by
  intro t
  have ok:=Clock.namedOld b P J L C s.val M.Z.pp M.Z.jp
    (by rw [Dates.endDate b K P J M.Z.pp M.Z.jp];exact s.isLt)
  have er (a:Fin 7):=M.error ok.1.le a
  have zero (z:s.val=0) (a:Fin 7) : Agreement B (1/H) (1/2)
      (raw δ r v N b x (.old s.val) a+drift δ r v B N b x t a) none := by
    dsimp only [t]
    rw [z]
    exact smallOrigin a
  have newer (a:Fin 7) (part:a=0 ∨ a=1) :
      Agreement B (1/H) (if s.val=0 then 1/2 else 0)
        (raw δ r v N b x (.old s.val) a+drift δ r v B N b x t a)
        (if s.val=0 then none else some false) := by
    by_cases z:s.val=0
    · simpa only [ite_eq_left z] using zero z a
    simp only [ite_eq_right z]
    refine ⟨rfl,guarded false ?_ (er a)⟩
    change 2*(1/H)≤raw δ r v N b x (.old s.val) a
    rw [show 2*(1/H)=2/H by ring]
    by_cases late:b<s.val
    · rcases part with rfl|rfl
      · exact (M.coldPair late).1
      · exact (M.coldPair late).2
    · obtain ⟨j,js⟩:=Nat.exists_eq_succ_of_ne_zero z
      rw [js]
      have hj:j<b:=by omega
      rcases part with rfl|rfl
      · exact (M.earlyExtra hj).1
      · exact (M.earlyExtra hj).2
  refine Fin.cases (newer 0 (Or.inl rfl)) (fun j=>Fin.cases (newer 1 (Or.inr rfl)) (fun a=>?_) j) i
  let w:=W x
  change Agreement _ _ (w.amount (w.calendarMark N b s a)) _ (tailAt (K:=K) (P:=P) («J»:=J) N b s.val a)
  rw [tail_eq w]
  cases mark:w.calendarMark N b s a with
  | half => exact zero (half_zero w N b s a mark) _
  | sat h =>
    refine ⟨rfl,guarded h ?_ (er _)⟩
    rw [show 2*(1/H)=2/H by ring]
    by_cases late:b<s.val
    · exact M.afterGuard late a h mark
    · have nz:s.val≠0:=by
        intro e;rw [e,start_mark] at mark;contradiction
      obtain ⟨j,js⟩:=Nat.exists_eq_succ_of_ne_zero nz
      rw [js] at mark ⊢
      exact M.earlyOld (by omega) a h mark
  | gate p =>
    have addr:=inverseAddress b N (ModularRead.excess N (s.val-1)) s a p
      (by simpa only [Model.calendarMark,dite_eq_left s.isLt] using mark)
    have fit:=M.gate p
    dsimp only at fit
    rw [addr] at fit
    change w.weight p=Real.sigmoid (-(B*(_+_)))
    rw [fit]
    apply (LogisticUniformCollision.HighBox.inverse M.Z.posB _).symm
    have bound:=Model.all_weights (tuned M.Z.scales (old x)) p
    have pos:0<1/Q:=one_div_pos.mpr (by linarith only [M.Z.scales.large])
    exact ⟨pos.trans_le ((unit_weight M.Z.scales (old x)).trans bound.1),bound.2.trans_lt (by norm_num)⟩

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
local notation "read₀" => (raw δ r v N b x)
local notation "dose₀" => (dwell δ r v N b x)
local notation "tag₀" => (tagged (K:=K) (P:=P) («J»:=J) N b)
local notation "err₀" => (drift δ r v B N b x)

lemma Matched.pairWeight {h j : ℕ} (hc:h<C) (jc:j<L) (side:Bool) :
    (D x).amount h j side∈Set.Icc (1/H) (1/4) := by
  obtain ⟨G,A⟩:=M.Z.both x
  have f:=A.phases hc jc
  have l:=A.heat
  have p:0≤1/H:=(one_div_pos.mpr (show 0<H by linarith only [M.Z.hp])).le
  have upper:=G.rates.2.2.2.2.1
  cases side <;> simp only [Schedule.amount,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;>
    linarith only [l,p,upper,f.1,f.2.1,f.2.2.1,f.2.2.2.1]

lemma Matched.pairAgreement {h j : ℕ} (hc:h<C) (jc:j<L) (side : Bool) (i:Fin 7) :
    let z:=Clock.Phase.pair h j side
    let t:=Clock.pairDate b P J L h j side
    Agreement B (1/H) (dose₀ z i) (read₀ z i+err₀ t i) (tag₀ z i) := by
  intro z t
  let R:=C-1-h
  have hr:R<C:=by dsimp only [R];omega
  have rev:C-1-R=h:=by dsimp only [R];omega
  have ok:=Clock.namedPair b P J L C h j M.Z.pp M.Z.jp hc jc side
  have er(a:Fin 7):=M.error ok.1.le a
  let chosen:Fin 7:=if side then 0 else 1
  let other:Fin 7:=if side then 1 else 0
  have goal₀:=M.pair (⟨R,hr⟩:Fin C) ⟨j,jc⟩ side
  dsimp only at goal₀
  rw [rev] at goal₀
  have fit:=M.pairWeight hr jc side
  have pos:0<1/H:=one_div_pos.mpr (by linarith only [M.Z.hp])
  have chosenEq:Agreement B (1/H) ((D x).amount R j side) (read₀ z chosen+err₀ t chosen) none:=by
    change _=Real.sigmoid (-(B*(_+_)))
    rw [goal₀]
    exact (LogisticUniformCollision.HighBox.inverse M.Z.posB ⟨pos.trans_le fit.1,fit.2.trans_lt (by norm_num)⟩).symm
  have cold (a:Fin 7) (g:2/H≤read₀ z a):Agreement B (1/H) 0 (read₀ z a+err₀ t a) (some false):=
    ⟨rfl,guarded false (by change 2*(1/H)≤_;rw [show 2*(1/H)=2/H by ring];exact g) (er a)⟩
  have otherEq:=cold other (M.opposite hc jc side)
  refine Fin.cases ?_ (fun a=>Fin.cases ?_ (fun v=>?_) a) i
  · cases side
    · exact otherEq
    · exact chosenEq
  · cases side
    · exact chosenEq
    · exact otherEq
  · cases side <;> exact cold v.succ.succ (M.inserted hc jc _ v)

lemma Matched.agreement (t:ℕ) (live:t<Clock.start b P J L C) (i:Fin 7) :
    Agreement B (1/H) (dose₀ (at₀ t) i) (read₀ (at₀ t) i+err₀ t i) (tag₀ (at₀ t) i) := by
  have addr:=Clock.address b P J L C t M.Z.jp M.Z.pp live
  cases phase:at₀ t with
  | old j=>
    change Clock.phase b P J L C t=.old j at phase
    rw [phase] at addr
    obtain ⟨bound,eq⟩:=addr
    rw [Dates.endDate b K P J M.Z.pp M.Z.jp] at bound
    exact eq ▸ M.oldAgreement (⟨j,bound⟩:Fin (ExpandedClock.horizon b K P J)) i
  | pair h j side=>
    change Clock.phase b P J L C t=.pair h j side at phase
    rw [phase] at addr
    exact addr.2.2 ▸ M.pairAgreement addr.1 addr.2.1 side i

lemma Matched.corrected (real : ℕ→Fin 7→ℝ) (T : ℕ) (live:T<Clock.start b P J L C)
    (init:∀i,real 0 i=0)
    (step:∀j<T,∀i,real (j+1) i=real j i+∑a,Real.sigmoid (-(B*real j a))*grams δ r v N x a i) :
    ∀j≤T,∀i,real j i=read₀ (at₀ j) i+err₀ j i := by
  apply corrected_run (fun j=>tag₀ (at₀ j)) (grams δ r v N x) (fun j=>read₀ (at₀ j)) real
    (fun j=>dose₀ (at₀ j)) T _ step _ _ _
  · intro i
    rw [init i]
    exact (origin (δ:=δ) (r:=r) (N:=N) (b:=b) (x:=x) i).symm
  · intro t ht i
    exact congrFun (M.nominal t (by omega)) i
  · intro t ht i h
    have eq:=M.agreement t (ht.trans live) i
    rw [h] at eq;exact eq
  · intro t ht i s h
    have eq:=M.agreement t (ht.trans live) i
    rw [h] at eq;exact eq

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
local notation "read₀" => (raw δ r v N b x)
local notation "err₀" => (drift δ r v B N b x)

lemma Matched.witness (t:ℕ) (live:t<Clock.start b P J L C) :
    ∃i,1/H≤Real.sigmoid (-(B*(read₀ (at₀ t) i+err₀ t i))) := by
  have addr:=Clock.address b P J L C t M.Z.jp M.Z.pp live
  have half:1/H≤(1:ℝ)/2:=one_div_le_one_div_of_le (by norm_num) (by linarith only [M.Z.hp])
  have qc:=(M.Z.both x).1.rates.2.2.2.2.2.2.1
  rw [←M.Z.calibrated] at qc
  have qp:0<Q:=by linarith only [M.Z.scales.large]
  have small:1/H≤1/Q:=one_div_le_one_div_of_le qp (by linarith only [qp,qc])
  cases phase:at₀ t with
  | old j=>
    change Clock.phase b P J L C t=.old j at phase
    rw [phase] at addr
    obtain ⟨hj,eq⟩:=addr
    rw [Dates.endDate b K P J M.Z.pp M.Z.jp] at hj
    let s : Fin (ExpandedClock.horizon b K P J):=⟨j,hj⟩
    let w:=W x
    obtain ⟨a,tag⟩:=activeMark w N b s
    refine ⟨a.succ.succ,?_⟩
    have T:=M.oldAgreement s a.succ.succ
    change Agreement B (1/H) (w.amount (w.calendarMark N b s a)) (_+_) (tailAt _ _ _ a) at T
    rw [tail_eq w] at T
    change Agreement B (1/H) (w.amount (w.calendarMark N b s a))
      (read₀ (.old j) a.succ.succ+err₀ (Clock.oldDate b P J L C j) a.succ.succ) (w.calendarMark N b s a).tail at T
    rw [eq] at T
    rcases tag with no|⟨p,proper⟩|hot
    · rw [no] at T;exact half.trans_eq T
    · rw [proper] at T
      exact (small.trans ((unit_weight M.Z.scales (old x)).trans (Model.all_weights (tuned M.Z.scales (old x)) p).1)).trans_eq T
    · rw [hot] at T
      have sign:=T.2
      change _≤ -(1/H) at sign
      have z: read₀ (.old j) a.succ.succ+err₀ t a.succ.succ≤0:=
        sign.trans (neg_nonpos.mpr (one_div_pos.mpr (by linarith only [M.Z.hp])).le)
      have s:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos M.Z.posB.le z))
      rw [Real.sigmoid_zero] at s
      exact half.trans (by simpa only [one_div] using s)
  | pair h j side=>
    change Clock.phase b P J L C t=.pair h j side at phase
    rw [phase] at addr
    obtain ⟨hc,jc,eq⟩:=addr
    let a:Fin 7:=if side then 0 else 1
    refine ⟨a,?_⟩
    have T:=M.pairAgreement hc jc side a
    have fit:=(M.pairWeight (show C-1-h<C by omega) jc side).1
    dsimp only at T
    rw [eq] at T
    cases side <;> exact fit.trans_eq T

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family
