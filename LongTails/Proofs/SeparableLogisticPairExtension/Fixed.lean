import LongTails.Proofs.SeparableLogisticPairExtension.Controls
import LongTails.Proofs.SeparableLogisticNestedPair.OutputSeparation

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticPivotClock (length)
noncomputable section

structure Parameters (δ r v c B τ Q : ℝ) (N : ℤ) (b K P : ℕ) : Prop where
  scales : Scales δ r N v τ Q P K
  large : (10:ℝ)^100≤v
  cheap : 10^200*v≤c
  lo : v≤10^9*(N:ℝ)
  hi : (N:ℝ)≤v
  kp : 0<K
  pp : 0<P
  heat : ThermalResolution.heat (resolution c)≤B
  calibrated : Q=Shooting.resolution v v
  len : (ExpandedClock.horizon b K P (sweepLength v):ℝ)≤v^4
  horizon : (Clock.horizon b K P (sweepLength v) (sweepLength c):ℝ)≤c^6

variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "X" => Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)
local notation "S₀" => launchMass N
local notation "H₀" => resolution c
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P (sweepLength v))
local notation "C" => Dates.count K P (sweepLength v)
local notation "m₀" => (fun x:X=>Model.b (W x)*SeparableLogisticMixedPivots.lower (Model.δ (W x)) P/8192)
local notation "β₀" => (fun x:X=>rate x/(2*S₀))

variable (Z : Parameters δ r v c B τ Q N b K P)
include Z

lemma Parameters.big : (10:ℝ)^100≤c:=by linarith only [Z.cheap,Z.large]
lemma Parameters.hp : 4≤resolution c := by
  change 4≤c^12
  have big:=Z.big
  exact (by linarith only [big] : 4≤c).trans (by simpa using pow_le_pow_right₀ (by linarith only [big] : 1≤c) (show 1≤12 by decide))
lemma Parameters.posB : 0<B :=
  (by linarith only [Z.hp] : 0<H₀).trans_le (ThermalResolution.above (by linarith only [Z.hp]) Z.heat)
lemma Parameters.both (x:X) :
    Scale c v S₀ (rate x) (m₀ x) ∧ Admissible (D x) (β₀ x) (m₀ x) (1/H₀) C :=
  resources b x Z.scales Z.large Z.cheap Z.lo Z.hi Z.kp Z.pp

lemma Parameters.tilts (x:X) :
    (u S₀ x).plus∈Set.Icc (0:ℝ) (1/S₀) ∧ (u S₀ x).minus∈Set.Icc (0:ℝ) (1/S₀) := by
  have G:=(Z.both x).1
  have S:=G.start
  have Y:=yFit x
  have U:=tilt_range S Y.1.1 Y.2.1.1 (by linarith only [S,Y.1.2]) (by linarith only [S,Y.2.1.2])
  have p:0≤1/(2*S₀):=by positivity [show 0<S₀ by linarith only [S]]
  exact ⟨⟨p.trans U.1,U.2.1⟩,p.trans U.2.2.1,U.2.2.2⟩

lemma Parameters.fit (x:X) :
    1/2≤(u S₀ x).unit (rate x) ∧ (u S₀ x).unit (rate x)≤1 ∧
    adjust (u S₀ x) v c (rate x)∈Set.Icc (1/c) (101/(100*c)) := by
  have G:=(Z.both x).1
  have S:=G.start
  have Y:=(yFit x).2.2
  have U:=Z.tilts x
  have sp:0<S₀:=by linarith
  have up : 1/S₀≤1:=(div_le_one sp).mpr (by linarith)
  have cp:0<c:=by linarith only [Z.big]
  have vp:0≤v:=by linarith only [Z.large]
  have p : (u S₀ x).plus∈Set.Icc (0:ℝ) 1:=⟨U.1.1,U.1.2.trans up⟩
  have m : (u S₀ x).minus∈Set.Icc (0:ℝ) 1:=⟨U.2.1,U.2.2.trans up⟩
  have high:101/(100*c)≤2/c:=(div_le_div_iff₀ (by positivity) cp).mpr (by linarith)
  have A:=priceBox (by linarith only [Z.big] : 8≤c) (by linarith only [Z.cheap,vp] : 16*v≤c)
    vp ⟨Y.1,Y.2.trans high⟩ p m
  exact ⟨A.2.2.1,A.2.2.2.1,narrowPriceBox (by linarith only [Z.big]) (by linarith only [Z.cheap,vp]) vp Y p m⟩

lemma Parameters.gram (x:X) (a i : Fin 7) : |grams δ r v N x a i|≤1 := by
  have R:=(Z.both x).1.rates
  let k:=rate x
  have kn:0<k:=R.1
  have ku:k≤1/4:=R.2.1
  have A:=(Z.both x).2
  have p : |-(D x).plus|≤1:=by rw [abs_neg,abs_of_nonneg (A.bp.le.trans A.ul)];linarith only [A.uu,R.2.2.2.2.1,A.bp]
  have m : |-(D x).minus|≤1:=by rw [abs_neg,abs_of_nonneg (A.bp.le.trans A.vl)];linarith only [A.vu,R.2.2.2.2.1,A.bp]
  have q:|2*k-1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have diag:|(1:ℝ)|≤1:=by norm_num
  have s:=Z.fit x
  have size:0≤(u S₀ x).unit k:=by linarith only [s.1]
  have core(f g : Fin 5) : |(u S₀ x).unit k*gramAt δ r N v (old x) f g + (1-(u S₀ x).unit k)|≤1:=by
    have base:=abs_le.mp (gram_unit Z.scales.core Z.scales.time Z.scales.size Z.scales.separated (old x) f g)
    exact abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left base.1 size,s.2.1],
      by nlinarith only [mul_le_mul_of_nonneg_left base.2 size]⟩
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun t=>?_) j) a
  · exact Fin.cases diag (fun j=>Fin.cases q (fun _=>p) j) i
  · exact Fin.cases q (fun j=>Fin.cases diag (fun _=>m) j) i
  · exact Fin.cases p (fun j=>Fin.cases m (fun g=>core t g) j) i

lemma Parameters.ghostBound (x:X) {t : ℕ} (ht:t≤Clock.horizon b K P (sweepLength v) (sweepLength c)) (i:Fin 7) :
    |drift δ r v B N b x t i|≤1/(10*B) := by
  have cp:0<c:=by linarith only [Z.big]
  have one:1≤c:=by linarith only [Z.big]
  have cap : (t:ℝ)≤c^6:=(Nat.cast_le.mpr ht).trans Z.horizon
  have tilt : (2*(t:ℝ))≤H₀^2:=by
    dsimp only [resolution]
    rw [←pow_mul]
    have high:=pow_le_pow_right₀ one (show 7≤12*2 by decide)
    have a:=mul_le_mul_of_nonneg_right (show 2≤c by linarith only [Z.big]) (pow_nonneg cp.le 6)
    nlinarith only [a,high,cap]
  have h:=ThermalResolution.tail (by linarith only [Z.hp] : 1≤H₀) Z.heat tilt
  apply (ghost_bound Z.posB.le _ _ (Z.gram x) _ t i).trans
  norm_num only [Nat.cast_ofNat]
  nlinarith only [mul_nonneg (Nat.cast_nonneg t (α:=ℝ)) (Real.exp_pos (-(B*(1/H₀)))).le,h]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
open SeparableLogisticBoxInverse (odds)
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "X" => Box K P J L τ Q c (resolution c)
local notation "H" => resolution c
local notation "S" => launchMass N
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)

def oldGoal (δ r v B : ℝ) (N : ℤ) (b : ℕ) (x:Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)) (p : Pivot K P (sweepLength v)) :=
  let j:=(sourceAddress b p).1.val
  let i:=(sourceAddress b p).2.succ.succ
  let z:=chartAtOld δ r v N b x j
  let U:=u (launchMass N) x
  let k:=rate x
  (odds ((model δ r v N x).weight p)/B-drift δ r v B N b x (Clock.oldDate b P (sweepLength v) (sweepLength c) (Dates.count K P (sweepLength v)) j) i-U.correction k z.p z.m)/U.unit k

def pairGoal (δ r v B : ℝ) (N : ℤ) (b : ℕ) (x:Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)) (h : Fin (Dates.count K P (sweepLength v))) (j : Fin (sweepLength c)) (side : Bool) :=
  let t:=Clock.pairDate b P (sweepLength v) (sweepLength c) ((Dates.count K P (sweepLength v))-1-h.val) j side
  odds ((schedule δ r v N b x).amount h j side)/B-drift δ r v B N b x t (if side then 0 else 1)

lemma pivots_late (b : ℕ) (p : Pivot K P J) : b<(sourceAddress b p).1.val := by
  cases p with
  | aux k s j plus => change b<SeparableLogisticPivotClock.offset b _ k+_
                      dsimp only [SeparableLogisticPivotClock.offset];omega
  | joint k plus => change b<SeparableLogisticPivotClock.offset b _ k+_
                    dsimp only [SeparableLogisticPivotClock.offset];omega
  | core k a =>
    cases a <;> change b<SeparableLogisticPivotClock.offset b _ k+_ <;>
      dsimp only [SeparableLogisticPivotClock.offset] <;> omega

variable (Z : Parameters δ r v c B τ Q N b K P)
include Z

lemma Parameters.jp : 0<J:=Nat.ceil_pos.mpr (by have := Z.large;positivity)
lemma Parameters.lp : 0<L:=Nat.ceil_pos.mpr (by have := Z.big;positivity)

lemma Parameters.rawTilt (x:X) (j : Fin (ExpandedClock.horizon b K P J)) (late:b<j.val) :
    let z:=chartAtOld δ r v N b x j
    let U:=u S x
    let k:=rate x;
    -(1/(8*Q))≤U.correction k z.p z.m ∧ U.correction k z.p z.m≤0 := by
  intro z U k
  let β:=k/(2*S)
  obtain ⟨G,A⟩:=Z.both x
  have T:=G.rates
  have old:=tuned Z.scales (Family.old x)
  have kind:=oldChartBounds b old A Z.jp Z.pp j late (by rw [Dates.endDate b K P J Z.pp Z.jp];exact j.isLt)
  have gain:=Dates.cumulative_step (W x) N b j
  have nn:0≤Dates.cumulative (W x) N b (j+1)-Dates.cumulative (W x) N b j:=by
    rw [gain,add_sub_cancel_left];exact (Dates.window old N b j).1
  have zero:=mul_nonneg A.bp.le nn
  have ct:=Z.tilts x
  have pos:0<S:=by linarith only [G.start]
  have up:=U.cold ct.1.1 ct.2.1 T.1 (T.2.1.trans (by norm_num)) (zero.trans kind.1)
    (zero.trans kind.2.1) kind.2.2.1 kind.2.2.2
  have max : U.mean≤1/S:=by dsimp only [Tilt.mean,U];linarith only [ct.1.2,ct.2.2]
  have price:=T.2.2.2.2.2.2.2.1
  change 129*β/S≤1/(8*Shooting.resolution v v) at price
  rw [←Z.calibrated] at price
  have bound : U.mean*(65*β)≤1/(8*Q):=by
    have h:=mul_le_mul_of_nonneg_right max (show 0≤65*β by linarith only [A.bp])
    have safe:=div_nonneg A.bp.le pos.le
    nlinarith only [h,price,safe,show 129*β/S=129*(β/S) by ring,show 1/S*(65*β)=65*(β/S) by ring]
  exact ⟨by linarith only [up.1,bound],up.2⟩

lemma Parameters.oldReady (x:X) (p : Pivot K P J) :
    |oldGoal δ r v B N b x p|≤1/Q ∧
    ((W x).weight p≤1/4→0≤oldGoal δ r v B N b x p) ∧
    (let site:=sourceAddress b p
     let z:=chartAtOld δ r v N b x site.1.val
     let U:=u S x
     U.unit (rate x)*oldGoal δ r v B N b x p+U.correction (rate x) z.p z.m+
       drift δ r v B N b x (Clock.oldDate b P J L C site.1.val) site.2.succ.succ=odds ((W x).weight p)/B) := by
  let t:=sourceAddress b p
  have ok:=Clock.namedOld b P J L C t.1.val Z.pp Z.jp
    (by rw [Dates.endDate b K P J Z.pp Z.jp];exact t.1.isLt)
  have er:=Z.ghostBound x ok.1.le t.2.succ.succ
  have G:=(Z.both x).1
  have T:=G.rates
  have wid:=T.2.2.2.2.2.2.1
  rw [←Z.calibrated] at wid
  have qp:0<Q:=by linarith only [Z.scales.large]
  have small:1/H≤1/Q:=one_div_le_one_div_of_le qp (by linarith only [wid,qp])
  have win:=tuned Z.scales (old x)
  have values:=Model.all_weights win p
  exact tiltTarget Z.hp Z.heat (small.trans ((unit_weight Z.scales (old x)).trans values.1)) values.2 er qp wid
    (Z.rawTilt x t.1 (pivots_late b p)) (Z.fit x).1

lemma Parameters.pairReady (x:X) (h : Fin C) (j : Fin L) (side : Bool) :
    pairGoal δ r v B N b x h j side∈Set.Icc (0:ℝ) (1/H) := by
  obtain ⟨G,A⟩:=Z.both x
  have T:=G.rates
  have pair:=A.phases h.isLt j.isLt
  have hr:=h.isLt
  have stamp:=Clock.namedPair b P J L C (C-1-h.val) j Z.pp Z.jp (by omega) j.isLt side
  have er:=Z.ghostBound x stamp.1.le (if side then 0 else 1)
  have fit:(D x).amount h j side∈Set.Icc (1/H) (1/4):=by
    have lower:=T.2.2.2.2.2.1
    have hp:=Z.hp
    have zero:0≤1/H:=(one_div_pos.mpr (by linarith)).le
    cases side <;> simp only [Schedule.amount,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [pair.1,pair.2.1,pair.2.2.1,pair.2.2.2.1,T.2.2.2.2.1,lower,zero]
  have inv:=ThermalResolution.inverse Z.hp Z.heat fit.1 (fit.2.trans (by norm_num)) er
  exact ⟨inv.2 fit.2,(abs_le.mp inv.1).2⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticBoxInverse (odds)
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)

def joint (x : X) : Cell K P J L→ℝ :=
  Sum.elim (adjustOld δ r v B N b (old x) (oldGoal δ r v B N b x))
    (Sum.elim ![((D x).stop C).p/(D x).plus,((D x).stop C).m/(D x).minus,
      adjust (u S x) v c (rate x)]
      (fun s=>pairGoal δ r v B N b x s.1 s.2.1 s.2.2))

variable (Z : Parameters δ r v c B τ Q N b K P)
include Z

lemma Parameters.oldHeat (x:X) : ThermalResolution.heat Q≤B := by
  have qp:1≤Q:=by linarith only [Z.scales.large]
  have room:=(Z.both x).1.rates.2.2.2.2.2.2.1
  rw [←Z.calibrated] at room
  have qh:Q≤H:=by linarith only [room,qp]
  have log:=Real.log_le_log (by linarith : 0<Q) qh
  apply le_trans _ Z.heat
  apply mul_le_mul qh _ _ (by linarith only [Z.hp])
  · linarith only [log]
  · linarith only [Real.log_nonneg qp]

lemma Parameters.fits (x:X) : joint (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x∈Box K P J L τ Q c H := by
  let W:=model δ r v N x
  let goal:=oldGoal δ r v B N b x
  have oldOK : adjustOld δ r v B N b (old x) goal∈Controls K P τ v Q:=by
    apply target_box Z.scales (Z.oldHeat x) Z.len _ _ (fun p=>(Z.oldReady x p).1)
    intro k s j side
    have win:=tuned Z.scales (old x)
    have lim:=(Model.aux_weight win k s j side).2
    exact (Z.oldReady x (.aux k s j side)).2.1 (lim.trans (by linarith only [win.bk,win.ku]))
  let D₁:=D x
  obtain ⟨G,A⟩:=Z.both x
  have mass:=A.bounds (le_refl C)
  have p:0<D₁.plus:=A.bp.trans_le A.ul
  have m:0<D₁.minus:=A.bp.trans_le A.vl
  have norm :
      ((D₁.stop C).p/D₁.plus)∈Set.Icc (0:ℝ) 1 ∧ ((D₁.stop C).m/D₁.minus)∈Set.Icc (0:ℝ) 1:=by
    have high:=mass.2.2
    change (D₁.stop C).p+(D₁.stop C).m≤_ at high
    exact ⟨⟨div_nonneg mass.1 p.le,(div_le_one p).mpr (by linarith only [high,mass.2.1,A.ul])⟩,
      div_nonneg mass.2.1 m.le,(div_le_one m).mpr (by linarith only [high,mass.1,A.vl])⟩
  have each (a : Cell K P J L) : Family.lo τ Q c a≤joint (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x a ∧
      joint (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x a≤Family.hi τ Q c H a := by
    rcases a with a|a
    · exact ⟨oldOK.1 a,oldOK.2 a⟩
    rcases a with i|⟨h,j,side⟩
    · fin_cases i
      · exact norm.1
      · exact norm.2
      · exact (Z.fit x).2.2
    · exact Z.pairReady x h j side
  exact ⟨fun a=>(each a).1,fun a=>(each a).2⟩

omit Z in
private lemma odds_cont {Y : Type*} [TopologicalSpace Y] {f : Y→ℝ} (cont : Continuous f)
    (pos : ∀y,0<f y) (small : ∀y,f y<1) : Continuous (fun y=>odds (f y)) :=
  ((continuous_const.sub cont).div cont (fun y=>(pos y).ne')).log
    (fun y=>(div_pos (sub_pos.mpr (small y)) (pos y)).ne')

lemma Parameters.continuous (a : Cell K P J L) :
    Continuous (fun x:X=>joint (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x a) := by
  have R:=Z.scales
  have vp:0<v:=by linarith only [Z.large]
  have cw:=physicalContinuous R.core R.time R.size vp R.separated (t:=1/Q) («J»:=J)
  let F:=continuousData (b:=b) («L»:=L) («H»:=H) R (by linarith only [Z.big] : 8≤c)
  have kk : Continuous (fun x:X=>rate x):=yn_cont 2
  have fit (x:X):0<(u S x).unit (rate x):=by linarith only [(Z.fit x).1]
  have cg (p : Pivot K P J) : Continuous (fun x:X=>oldGoal δ r v B N b x p) := by
    have dose:=(weight_cont cw p).comp (old_cont (c:=c) («H»:=H) («L»:=L))
    have ok (x:X):0<(model δ r v N x).weight p ∧ (model δ r v N x).weight p<1:=by
      have bounds:=Model.all_weights (tuned R (old x)) p
      exact ⟨(one_div_pos.mpr (pow_pos vp 4)).trans_le ((min_weight R (old x)).trans bounds.1),bounds.2.trans_lt (by norm_num)⟩
    have cl:=odds_cont dose (fun x=>(ok x).1) (fun x=>(ok x).2)
    let idx:=sourceAddress b p
    have pair:=F.chart (.old idx.1.val)
    have f:=(F.slow.neg.mul ((pair.1.add pair.2).div_const 2)).sub
      (((kk.mul F.fast).div (continuous_const.sub kk) (fun x=>(sub_pos.mpr (F.kpos x).2).ne')).mul ((pair.1.sub pair.2).div_const 2))
    exact (((cl.div_const B).sub (F.drift B _ idx.2.succ.succ)).sub f).div F.unit (fun x=>(fit x).ne')
  rcases a with z|z
  · rcases z with i|p
    · exact (feedback_cont (B:=B) (burn:=b) R (.inl i)).comp old_cont
    · cases p with
      | aux _ _ _ _ | joint _ _ => exact cg _
      | core k a =>
        have ku:=cw.kx.comp (old_cont (c:=c) («H»:=H) («L»:=L))
        have vs : Continuous (fun x:X=>slope N (old x)):=by
          have z:=(cw.b.div cw.kx (fun x=>(cw.kp x).ne')).comp (old_cont (c:=c) («H»:=H) («L»:=L))
          convert z using 1
          funext x
          change slope N (old x)=priceScale δ r N v (old x)*slope N (old x)/priceScale δ r N v (old x)
          exact (mul_div_cancel_left₀ _ (cw.kp (old x)).ne').symm
        exact ((cg _).sub ((correction_cont cw k a).comp old_cont)).div
          (continuous_const.sub (ku.mul (vs.pow 2))) (fun x=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (slope_room R (old x)).2).ne')
  rcases z with i|⟨h,j,side⟩
  · have p:=(kk.mul F.plus)
    have m:=(kk.mul F.minus)
    fin_cases i
    · exact (F.stop C).1.div p (fun x=>((Z.both x).2.bp.trans_le (Z.both x).2.ul).ne')
    · exact (F.stop C).2.div m (fun x=>((Z.both x).2.bp.trans_le (Z.both x).2.vl).ne')
    · apply continuous_const.div (continuous_const.sub ((continuous_const.mul ((continuous_const.add F.slow).pow 2)).div F.unit (fun x=>(fit x).ne')))
      intro x ne
      have pos:=(Z.fit x).2.2.1
      change 1/c≤1/(c-v*(1+(u S x).mean)^2/(u S x).unit (rate x)) at pos
      change c-v*(1+(u S x).mean)^2/(u S x).unit (rate x)=0 at ne
      rw [ne,div_zero] at pos
      exact (not_le_of_gt (one_div_pos.mpr (by linarith only [Z.big] : 0<c))) pos
  · have pair:=F.stage h j
    have active : Continuous (fun x:X=>(D x).amount h j side):=by
      cases side
      · exact (pair.2.add ((continuous_const.sub (continuous_const.mul kk)).mul (pair.1.sub (target_cont _ _ true)))).sub (target_cont _ _ false)
      · exact pair.1.sub (target_cont _ _ true)
    have bounds (x:X) : 0<(D x).amount h j side ∧ (D x).amount h j side<1:=by
      have A:=(Z.both x).2
      have vals:=A.phases h.isLt j.isLt
      have pos:=mul_pos A.bp A.mp
      have small:=(Z.both x).1.rates.2.2.2.2.1
      cases side <;> simp only [Schedule.amount,Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;> linarith only [vals.1,vals.2.1,vals.2.2.1,vals.2.2.2.1,pos,small]
    exact ((odds_cont active (fun x=>(bounds x).1) (fun x=>(bounds x).2)).div_const B).sub (F.drift B _ _)

lemma Parameters.fixed :
    ∃x:X,joint (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x=x.val := by
  let l:=Family.lo (K:=K) (P:=P) («J»:=J) («L»:=L) τ Q c
  let h:=Family.hi (K:=K) (P:=P) («J»:=J) («L»:=L) τ Q c H
  have cp:0<c:=by linarith only [Z.big]
  have qp:0<Q:=by linarith only [Z.scales.large]
  have v0:0≤1/Q:=(one_div_pos.mpr qp).le
  have h0:0≤1/H:=(one_div_pos.mpr (by linarith only [Z.hp])).le
  have k0:1/c≤101/(100*c):=(div_le_div_iff₀ cp (by positivity)).mpr (by linarith)
  have τn:=Z.scales.time.noise.le
  have le:l≤h:=by
    rintro (i|i)
    · rcases i with i|p
      · fin_cases i <;> norm_num [l,h,Family.lo,Family.hi,low,high]
      · cases p <;> dsimp [l,h,Family.lo,Family.hi,low,high] <;> linarith
    · rcases i with i|w
      · fin_cases i <;> first | exact k0 | norm_num [l,h,Family.lo,Family.hi]
      · exact h0
  have ne:(Set.Icc l h).Nonempty:=⟨l,le_rfl,le⟩
  let f : ContinuousMap X X :=⟨fun x=>⟨joint x,Z.fits x⟩,(continuous_pi Z.continuous).subtype_mk _⟩
  obtain ⟨x,fix⟩:=brouwer_fixed_point (Set.Icc l h) (convex_Icc ..) isCompact_Icc ne f
  exact ⟨x,congrArg Subtype.val fix⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family
