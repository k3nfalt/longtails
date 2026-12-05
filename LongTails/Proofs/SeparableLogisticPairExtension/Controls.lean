import LongTails.Proofs.SeparableLogisticPairExtension.Scale
import LongTails.Proofs.SeparableLogisticPairExtension.History
import LongTails.Proofs.SeparableLogisticPairExtension.Geometry

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair
open SeparableLogisticNestedPair.Shooting
noncomputable section
variable {K P J L : ℕ} {τ Q c H : ℝ}

abbrev Cell (K P J L : ℕ) := Axis K P J ⊕ (Fin 3 ⊕ (Fin (Dates.count K P J) × Fin L × Bool))

def lo (τ Q c : ℝ) : Cell K P J L→ℝ :=
  Sum.elim (low τ (1/Q)) (Sum.elim ![0,0,1/c] (fun _=>0))

def hi (τ Q c H : ℝ) : Cell K P J L→ℝ :=
  Sum.elim (high τ (1/Q)) (Sum.elim ![1,1,101/(100*c)] (fun _=>1/H))

abbrev Box (K P J L : ℕ) (τ Q c H : ℝ) := Set.Icc (lo (K:=K) (P:=P) (J:=J) (L:=L) τ Q c) (hi τ Q c H)

def old (x : Box K P J L τ Q c H) : Cube K P J τ (1/Q) :=
  ⟨fun i=>x.val (.inl i),fun i=>x.property.1 (.inl i),fun i=>x.property.2 (.inl i)⟩

lemma old_cont : Continuous (old (K:=K) (P:=P) (J:=J) (L:=L) (τ:=τ) (Q:=Q) (c:=c) (H:=H)) :=
by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (Sum.inl i : Cell K P J L)).comp
    (continuous_subtype_val : Continuous fun x : Box K P J L τ Q c H=>x.val)

def yn (x : Box K P J L τ Q c H) (i : Fin 3) := x.val (.inr (.inl i))
def u (S : ℝ) (x : Box K P J L τ Q c H) := tilt S (yn x 0) (yn x 1)
def rate (x : Box K P J L τ Q c H) := yn x 2

lemma yFit (x : Box K P J L τ Q c H) :
    yn x 0∈Set.Icc (0:ℝ) 1 ∧ yn x 1∈Set.Icc (0:ℝ) 1 ∧ rate x∈Set.Icc (1/c) (101/(100*c)) :=
  ⟨⟨x.property.1 (.inr (.inl 0)),x.property.2 (.inr (.inl 0))⟩,
   ⟨x.property.1 (.inr (.inl 1)),x.property.2 (.inr (.inl 1))⟩,
   ⟨x.property.1 (.inr (.inl 2)),x.property.2 (.inr (.inl 2))⟩⟩

def target (x : Box K P J L τ Q c H) (h j : ℕ) (b : Bool) :=
  if r:h<Dates.count K P J ∧ j<L then x.val (.inr (.inr (⟨h,r.1⟩,⟨j,r.2⟩,b))) else 0

lemma targetFit (x : Box K P J L τ Q c H) (hp : 0<H) (h j : ℕ) (b : Bool) :
    target x h j b∈Set.Icc (0:ℝ) (1/H) := by
  unfold target
  split
  next r=>exact ⟨x.property.1 (.inr (.inr (⟨h,r.1⟩,⟨j,r.2⟩,b))),x.property.2 (.inr (.inr (⟨h,r.1⟩,⟨j,r.2⟩,b)))⟩
  next=>exact ⟨le_rfl,(one_div_pos.mpr hp).le⟩

def model (δ r v : ℝ) (N : ℤ) (x : Box K P J L τ Q c H) := physical δ r N v (old x)

def schedule (δ r v : ℝ) (N : ℤ) (burn : ℕ) (x : Box K P J L τ Q c H) : Schedule where
  rate := 1-2*rate x
  plus := rate x*(u (launchMass N) x).plus
  minus := rate x*(u (launchMass N) x).minus
  length := L
  weight := reversedWeight (model δ r v N x) N burn
  left h j := target x h j true
  right h j := target x h j false

lemma resources {δ r v : ℝ} {N : ℤ} (burn : ℕ)
    (x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c))
    (oldScale : Scales δ r N v τ Q P K) (vbig : (10:ℝ)^100≤v) (cheap : 10^200*v≤c)
    (nl : v≤10^9*(N:ℝ)) (nh : (N:ℝ)≤v) (kz : 0<K) (pp : 0<P) :
    let w:=model δ r v N x
    let k:=rate x
    let S:=launchMass N
    let b:=k/(2*S)
    let m:=w.b*SeparableLogisticMixedPivots.lower w.δ P/8192
    let D:=schedule δ r v N burn x
    Scale c v S k m ∧ Admissible D b m (1/resolution c) (Dates.count K P (sweepLength v)) := by
  intro w k S b m D
  have hn : 100≤N:=by exact_mod_cast oldScale.size
  have bounds:=launchMass_bounds hn
  have nr:=oldScale.size
  have sp : 2≤S:=by change 2≤launchMass N;linarith only [bounds.1,nr]
  have V:=yFit x
  have vp:0<v:=by linarith only [vbig]
  have cbig : (10:ℝ)^100≤c:=by linarith only [cheap,vbig,vp]
  have cp:0<c:=by linarith only [cbig]
  have W:=tuned oldScale (old x)
  have ml : 1/v^4≤m:=min_weight oldScale (old x)
  have last : Fin K:=⟨0,kz⟩
  have mh : m≤1:=by
    have dose:=Model.all_weights W (.core last .third)
    linarith only [show m≤_ from dose.1,dose.2]
  have G : Scale c v S k m:=⟨vbig,cheap,by dsimp only [S];linarith only [nl,bounds.1,nr],
    by dsimp only [S];linarith only [nh,bounds.2],sp,V.2.2,ml,mh⟩
  have e:=G.rates
  have kr:0<k:=e.1
  have k4:k≤1/4:=e.2.1
  have bp:0<b:=e.2.2.1
  have vals:=tilt_range sp V.1.1 V.2.1.1 (by linarith only [sp,V.1.2]) (by linarith only [sp,V.2.1.2])
  have tight : 1≤c*k ∧ c*k≤101/100 := by
    have V0:=V.2.2
    change k∈Set.Icc (1/c) (101/(100*c)) at V0
    constructor
    · nlinarith only [(div_le_iff₀ cp).mp V0.1]
    · nlinarith only [(le_div_iff₀ (by positivity : 0<100*c)).mp V0.2]
  have length:=lengthWindow (by linarith only [cbig] : 1000≤c) kr tight
  have left (z : ℝ) (low : 1/(2*S)≤z) (high : z≤1/S) : b≤k*z ∧ k*z≤2*b:=by
    have l:=mul_le_mul_of_nonneg_left low kr.le
    have h:=mul_le_mul_of_nonneg_left high kr.le
    dsimp only [b];constructor <;> linarith only [l,h,show k*(1/S)=2*(k/(2*S)) by ring,show k*(1/(2*S))=k/(2*S) by ring]
  have plus:=left _ vals.1 vals.2.1
  have minus:=left _ vals.2.2.1 vals.2.2.2
  have hp:0<resolution c:=pow_pos cp 12
  have jpos:0<sweepLength v:=Nat.ceil_pos.mpr (by positivity)
  refine ⟨G,⟨?_,?_,bp,plus.1,plus.2,minus.1,minus.2,(one_div_pos.mpr (pow_pos vp 4)).trans_le ml,
    (one_div_pos.mpr hp).le,e.2.2.2.2.2.1,length.2,?_,?_,?_,?_⟩⟩
  · change 1/2≤1-2*k;linarith only [k4]
  · change 1-2*k≤1;linarith only [kr]
  · exact fun h lt=>(reversedBounds W N burn h lt pp jpos).1
  · exact fun h lt=>(reversedBounds W N burn h lt pp jpos).2
  · exact fun h _ j=>targetFit x hp h j true
  · exact fun h _ j=>targetFit x hp h j false

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair
open SeparableLogisticNestedPair.Shooting
noncomputable section
variable {K P J L : ℕ} {τ Q c H : ℝ}

def chartAtOld (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P J L τ Q c H) (j : ℕ) : Scores :=
  let w:=model δ r v N x
  let C:=Dates.count K P J
  let D:=schedule δ r v N b x
  let S:=Dates.cumulative w N b j
  if j=0 then ⟨0,0⟩ else if j≤b then ⟨rate x-D.plus*S,rate x-D.minus*S⟩ else
    let h:=Clock.oldBlock b P J C j
    let rem:=Dates.cumulative w N b (Dates.time b P J (h+1))-S
    addBlock (D.stop (C-1-h)) D.plus D.minus rem

def chart (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P J L τ Q c H) : Clock.Phase→Scores
  | .old j=>chartAtOld δ r v N b x j
  | .pair h j side=>(schedule δ r v N b x).pre (Dates.count K P J-1-h) j side

def oldIndex (b P J : ℕ) : Clock.Phase→ℕ
  | .old j=>j
  | .pair h _ _=>Dates.time b P J h

def raw (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P J L τ Q c H) (z : Clock.Phase) : Fin 7→ℝ :=
  let p:=chart δ r v N b x z
  let j:=oldIndex b P J z
  let w:=model δ r v N x
  let U:=u (launchMass N) x
  let k:=rate x
  join p.p p.m (fun i=>U.unit k*readout δ r N v (old x) (w.coefficients N b j) i+U.correction k p.p p.m)

def grams (δ r v : ℝ) (N : ℤ) (x : Box K P J L τ Q c H) (a : Fin 7) : Fin 7→ℝ :=
  let U:=u (launchMass N) x
  let k:=rate x
  let p:=join 1 (2*k-1) (fun _ : Fin 5=> -(k*U.plus))
  let m:=join (2*k-1) 1 (fun _ : Fin 5=> -(k*U.minus))
  let f:=fun i=>join (-(k*U.plus)) (-(k*U.minus)) (fun j=>U.unit k*gramAt δ r N v (old x) i j+(1-U.unit k))
  join p m f a

def tagged (N : ℤ) (b : ℕ) : Clock.Phase→Fin 7→Option Bool
  | .old j=>
    let t:=if j=0 then none else some false
    join t t (tailAt (K:=K) (P:=P) (J:=J) N b j)
  | .pair _ _ side=>join (if side then none else some false) (if side then some false else none) (fun _=>some false)

def dwell (δ r v : ℝ) (N : ℤ) (b : ℕ) (x : Box K P J L τ Q c H) : Clock.Phase→Fin 7→ℝ
  | .old j=>
    let w:=model δ r v N x
    let d:=if j=0 then (1:ℝ)/2 else 0
    join d d (fun i=>w.amount (w.calendarMark N b j i))
  | .pair h j side=>
    let w:=(schedule δ r v N b x).amount (Dates.count K P J-1-h) j side
    join (if side then w else 0) (if side then 0 else w) (fun _=>0)

def site (b : ℕ) (t : ℕ) := Clock.phase b P J L (Dates.count K P J) t

def drift (δ r v B : ℝ) (N : ℤ) (b : ℕ) (x : Box K P J L τ Q c H) :=
  let site:=site (K:=K) (P:=P) (J:=J) (L:=L) b
  ghost B (1/H) (fun t=>tagged (K:=K) (P:=P) (J:=J) N b (site t)) (grams δ r v N x)
    (fun t=>raw δ r v N b x (site t))

lemma oldChartBounds {δ r v : ℝ} {N : ℤ} (b : ℕ) {x : Box K P J L τ Q c H}
    {m β : ℝ} (W : (model δ r v N x).Windows τ (1/Q))
    (A : Admissible (schedule δ r v N b x) β m (1/H) (Dates.count K P J))
    (jp : 0<J) (pp : 0<P) (j : ℕ) (late : b<j) (live : j<Dates.time b P J (Dates.count K P J)) :
    let z:=chartAtOld δ r v N b x j
    let w:=model δ r v N x
    let s:=Dates.cumulative w N b (j+1)-Dates.cumulative w N b j
    β*s≤z.p ∧ β*s≤z.m ∧ z.p≤65*β ∧ z.m≤65*β := by
  intro z w s
  let D:=schedule δ r v N b x
  let C:=Dates.count K P J
  let h:=Clock.oldBlock b P J C j
  let end':=Dates.time b P J (h+1)
  let rem:=Dates.cumulative w N b end'-Dates.cumulative w N b j
  have pos:=Clock.oldBounds b P J C j (by omega) live
  change h<C ∧ Dates.time b P J h≤j ∧ j<end' at pos
  have up:=Dates.gap b P J h jp pp
  change _ ∧ end'≤Dates.time b P J h+5 at up
  have len:end'-j≤5:=by omega
  have lenR:((end'-j:ℕ):ℝ)≤5:=by exact_mod_cast len
  have room:=Dates.duration W N b j (end'-j)
  rw [Nat.add_sub_of_le pos.2.2.le] at room
  have nxt:=Dates.duration W N b (j+1) (end'-(j+1))
  rw [Nat.add_sub_of_le pos.2.2] at nxt
  have cap:rem≤25:=by dsimp only [rem];linarith only [room.2,lenR]
  have pay:s≤rem:=by dsimp only [s,rem];linarith only [nxt.1]
  have rn:0≤rem:=sub_nonneg.mpr room.1
  have state:=A.bounds (show C-1-h≤C by omega)
  let last:=D.stop (C-1-h)
  change 0≤last.p ∧ 0≤last.m ∧ last.p+last.m≤β at state
  have eq:z=addBlock last D.plus D.minus rem:=by
    simp only [z,chartAtOld,ite_eq_right (by omega : j≠0),ite_eq_right (by omega : ¬j≤b)]
    rfl
  rw [eq];dsimp only [addBlock]
  have l:=mul_le_mul_of_nonneg_right A.ul rn
  have r:=mul_le_mul_of_nonneg_right A.vl rn
  have one:=mul_le_mul_of_nonneg_left pay A.bp.le
  have el:=mul_le_mul A.uu cap rn (by linarith only [A.bp])
  have er:=mul_le_mul A.vu cap rn (by linarith only [A.bp])
  constructor
  · linarith only [state.1,l,one]
  refine ⟨by linarith only [state.2.1,r,one],?_,?_⟩ <;> linarith only [state.1,state.2.1,state.2.2,el,er,A.bp]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
variable {K P J L : ℕ} {τ Q c H : ℝ}

lemma yn_cont (i : Fin 3) : Continuous (fun x : Box K P J L τ Q c H=>yn x i) :=
  (continuous_apply (Sum.inr (Sum.inl i) : Cell K P J L)).comp continuous_subtype_val

lemma target_cont (h j : ℕ) (b : Bool) : Continuous (fun x : Box K P J L τ Q c H=>target x h j b) := by
  by_cases ok:h<Dates.count K P J ∧ j<L
  · simp only [target,dite_eq_left ok]
    exact (continuous_apply (Sum.inr (Sum.inr (⟨h,ok.1⟩,⟨j,ok.2⟩,b)) : Cell K P J L)).comp continuous_subtype_val
  · simp only [target,dite_eq_right ok];exact continuous_const

variable {δ r v : ℝ} {N : ℤ} {b : ℕ}
local notation "X" => Box K P (sweepLength v) L τ Q c H

structure ContinuousData where
  core : Scales δ r N v τ Q P K
  sum : ∀j,Continuous (fun x:X=>Dates.cumulative (model δ r v N x) N b j)
  plus : Continuous (fun x:X=>(u (launchMass N) x).plus)
  minus : Continuous (fun x:X=>(u (launchMass N) x).minus)
  slow : Continuous (fun x:X=>(u (launchMass N) x).mean)
  fast : Continuous (fun x:X=>(u (launchMass N) x).skew)
  unit : Continuous (fun x:X=>(u (launchMass N) x).unit (rate x))
  kpos : ∀x:X,0<rate x ∧ rate x<1
  read : ∀j i,Continuous (fun x:X=>readout δ r N v (old x) ((model δ r v N x).coefficients N b j) i)
  gram : ∀a i,Continuous (fun x:X=>gramAt δ r N v (old x) a i)

lemma continuousData (S : Scales δ r N v τ Q P K) (cp : 8≤c) :
    ContinuousData (K:=K) (P:=P) (L:=L) (H:=H) (c:=c) (b:=b) (δ:=δ) (r:=r) (N:=N) (v:=v) (τ:=τ) (Q:=Q) := by
  let w:=physical δ r N v (K:=K) (P:=P) (J:=sweepLength v) (τ:=τ) (t:=1/Q)
  have vp:0<v:=by linarith only [S.cap]
  have cw : ContinuousModel w:=physicalContinuous S.core S.time S.size vp S.separated
  have cs(j):Continuous (fun x:X=>Dates.cumulative (model δ r v N x) N b j):=
    continuous_finsetSum _ (fun i _=>(coef_cont cw N b j i).comp old_cont)
  have ss:=launchMass_bounds (N:=N) (by exact_mod_cast S.size)
  have sp:0<launchMass N:=by linarith only [ss.1,S.size]
  have up:Continuous (fun x:X=>(u (launchMass N) x).plus):=
    continuous_const.div (continuous_const.add (yn_cont 0)) (fun x=>(add_pos_of_pos_of_nonneg sp (yFit x).1.1).ne')
  have um:Continuous (fun x:X=>(u (launchMass N) x).minus):=
    continuous_const.div (continuous_const.add (yn_cont 1)) (fun x=>(add_pos_of_pos_of_nonneg sp (yFit x).2.1.1).ne')
  have mean:= (up.add um).div_const 2
  have skew:= (up.sub um).div_const 2
  have kk:Continuous (fun x:X=>rate x):=yn_cont 2
  have range (x:X):0<rate x ∧ rate x<1:=by
    have fit:=(yFit x).2.2
    have pos:0<c:=by linarith
    exact ⟨(one_div_pos.mpr pos).trans_le fit.1,fit.2.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))⟩
  refine ⟨S,cs,up,um,mean,skew,?_,range,?_,?_⟩
  · exact (continuous_const.sub (kk.mul (mean.pow 2))).sub (((kk.pow 2).mul (skew.pow 2)).div
      (continuous_const.sub kk) (fun x=>(sub_pos.mpr (range x).2).ne'))
  · exact fun j i=>(readout_cont S.core S.time S.size vp S.separated
      (fun x=> (w x).coefficients N b j) (coef_cont cw N b j) i).comp old_cont
  · exact fun a i=>(readout_cont S.core S.time S.size vp S.separated
      (fun _ z=>if z=a then 1 else 0) (fun _=>continuous_const) i).comp old_cont

variable (F : ContinuousData (K:=K) (P:=P) (L:=L) (H:=H) (c:=c) (b:=b) (δ:=δ) (r:=r) (N:=N) (v:=v) (τ:=τ) (Q:=Q))
include F
local notation "D" => (schedule δ r v N b : X→Schedule)

lemma ContinuousData.stop (h : ℕ) : ContinuousScores (fun x:X=>(D x).stop h) := by
  have k:Continuous (fun x:X=>rate x):=yn_cont 2
  have plus:=k.mul F.plus
  have minus:=k.mul F.minus
  induction h with
  | zero=>exact ⟨continuous_const,continuous_const⟩
  | succ h ih=>
    have dose : Continuous (fun x:X=>(D x).weight h):=(F.sum _).sub (F.sum _)
    apply walk_cont (continuous_const.sub (continuous_const.mul k)) _ (fun j=>target_cont h j true) (fun j=>target_cont h j false)
    exact ⟨ih.1.add (plus.mul dose),ih.2.add (minus.mul dose)⟩

lemma ContinuousData.stage (h j : ℕ) : ContinuousScores (fun x:X=>(D x).stage h j) := by
  have k:Continuous (fun x:X=>rate x):=yn_cont 2
  have dose : Continuous (fun x:X=>(D x).weight h):=(F.sum _).sub (F.sum _)
  have s:=F.stop h
  exact walk_cont (continuous_const.sub (continuous_const.mul k))
    ⟨s.1.add ((k.mul F.plus).mul dose),s.2.add ((k.mul F.minus).mul dose)⟩
    (fun j=>target_cont h j true) (fun j=>target_cont h j false) j

lemma ContinuousData.chart (z : Clock.Phase) : ContinuousScores (fun x:X=>Family.chart δ r v N b x z) := by
  have k:Continuous (fun x:X=>rate x):=yn_cont 2
  cases z with
  | pair h j side =>
    cases side
    · exact F.stage _ (j+1)
    · exact before_cont (continuous_const.sub (continuous_const.mul k)) (target_cont _ _ true) (F.stage _ j)
  | old j =>
    by_cases zero:j=0
    · simp only [Family.chart,chartAtOld,ite_eq_left zero];exact ⟨continuous_const,continuous_const⟩
    by_cases early:j≤b
    · simp only [Family.chart,chartAtOld,ite_eq_right zero,ite_eq_left early]
      exact ⟨k.sub ((k.mul F.plus).mul (F.sum j)),k.sub ((k.mul F.minus).mul (F.sum j))⟩
    · simp only [Family.chart,chartAtOld,ite_eq_right zero,ite_eq_right early]
      have rem:=(F.sum (Dates.time b P (sweepLength v) (Clock.oldBlock b P (sweepLength v) (Dates.count K P (sweepLength v)) j+1))).sub (F.sum j)
      exact ⟨(F.stop _).1.add ((k.mul F.plus).mul rem),(F.stop _).2.add ((k.mul F.minus).mul rem)⟩

lemma ContinuousData.raw (z : Clock.Phase) (i : Fin 7) : Continuous (fun x:X=>Family.raw δ r v N b x z i) := by
  have p:=F.chart z
  refine Fin.cases p.1 (fun j=>Fin.cases p.2 (fun i=>?_) j) i
  have avg:=(p.1.add p.2).div_const 2
  have diff:=(p.1.sub p.2).div_const 2
  have k:Continuous (fun x:X=>rate x):=yn_cont 2
  have a:=F.slow.neg.mul avg
  have d:=((k.mul F.fast).div (continuous_const.sub k) (fun x=>(sub_pos.mpr (F.kpos x).2).ne')).mul diff
  exact (F.unit.mul (F.read _ i)).add (a.sub d)

lemma ContinuousData.grams (a i : Fin 7) : Continuous (fun x:X=>Family.grams δ r v N x a i) := by
  have k:Continuous (fun x:X=>rate x):=yn_cont 2
  have off:=((continuous_const (y:=(2:ℝ))).mul k).sub (continuous_const (y:=(1:ℝ)))
  have p:=(k.mul F.plus).neg
  have m:=(k.mul F.minus).neg
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun t=>?_) j) a
  · exact Fin.cases continuous_const (fun j=>Fin.cases off (fun _=>p) j) i
  · exact Fin.cases off (fun j=>Fin.cases continuous_const (fun _=>m) j) i
  · exact Fin.cases p (fun j=>Fin.cases m (fun s=>(F.unit.mul (F.gram t s)).add (continuous_const.sub F.unit)) j) i

lemma ContinuousData.drift (B : ℝ) (t : ℕ) (i : Fin 7) :
    Continuous (fun x:X=>Family.drift δ r v B N b x t i) :=
  ghost_continuous B (1/H) _ _ _ F.grams (fun _ j=>F.raw _ j) t i

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family
