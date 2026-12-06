import LongTails.Proofs.SeparableLogisticOneLink.Trajectory

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open OneLinkClock (width stride)
open OneLinkMotion (lastTime)
variable {K P J:ℕ}
noncomputable section
private lemma revIndex {n a:ℕ} (h:a<n):∃k:Fin n,n-1-k.val=a:=⟨⟨n-1-a,by omega⟩,by dsimp;omega⟩
lemma coverage (b:ℕ) (t:Fin (total b K P J)) (post:b<t.val):
    ∃ k:Fin K,(∃i:Fin P,(∃j:Fin J,∃p:Bool,t.val=auxDate b k i j p) ∨
      t.val=coreDate J b k (.pair i true)) ∨ (∃ d:Fin 4,t.val=lastTime (P:=P) (J:=J) b k d):=by
  let x:=t.val-(b+1)
  let W:=width P J
  let S:=stride J
  have wp:0<W:=by dsimp [W,width];omega
  have sp:0<S:=by dsimp [S,stride];omega
  have cap:x<K*W:=by have f:=t.isLt;dsimp only [total] at f;dsimp only [x,W];omega
  have ki:x/W<K:=(Nat.div_lt_iff_lt_mul wp).mpr cap
  obtain ⟨k,ke⟩:=revIndex ki
  let u:=x%W
  have eq:t.val=base (P:=P) b J k+u:=by
    have z:=Nat.div_add_mod' x W
    dsimp only [base];rw [ke]
    change t.val=b+1+(x/W)*W+u
    dsimp only [u,x] at *;omega
  refine ⟨k,?_⟩
  by_cases l:u<P*S
  · left
    have dlt:u/S<P:=(Nat.div_lt_iff_lt_mul sp).mpr l
    obtain ⟨i,ie⟩:=revIndex dlt
    let h:=u%S
    have hl:h<S:=Nat.mod_lt _ sp
    have e:t.val=cell k i b J+h:=by
      rw [eq];dsimp only [cell];rw [ie];have z:=Nat.div_add_mod' u S;change _+u=_+(u/S)*S+h;dsimp only [h] at *;omega
    refine ⟨i,?_⟩
    by_cases micro:h<2*J
    · left
      obtain ⟨j,je⟩:=revIndex (show h/2<J by omega)
      let p:=decide (h%2=1)
      refine ⟨j,p,?_⟩
      rw [e];dsimp only [auxDate,cell];rw [je]
      dsimp only [p];split <;> rename_i cond <;> simp at cond <;> omega
    · right;rw [(dates b k i).1,e];dsimp only [S,stride] at hl;omega
  · right
    have ub:u<W:=Nat.mod_lt _ wp
    have dl:u-P*S<4:=by dsimp only [W,width] at ub;change u<P*S+4 at ub;omega
    refine ⟨⟨u-P*S,dl⟩,?_⟩
    rw [eq];dsimp only [lastTime];change _+u=_+(P*S+(u-P*S));omega

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion
open SeparableLogisticMixedEpoch (Frame)
noncomputable section

lemma helperBalance (f:Frame) (n:Fin 5→ℝ):
    FiveGram.coreReads f n 2=f.s*n 2-(f.b+f.k*f.a)*FiveGram.coreReads f n 0-f.k*FiveGram.coreReads f n 1:=by
  simp [FiveGram.coreReads,Frame.d,Frame.z,Frame.m]
  ring

lemma helperFloor {δ r v β κ:ℝ} (shape:SeparableLogisticShiftedShape.Scale δ r v)
    (B:|β|≤1) (K:|κ|≤1) (n:Fin 5→ℝ)
    (helper:v≤n 2)
    (small:∀i:Fin 2,FiveGram.coreReads (SeparableLogisticShiftedScale.frame δ r β κ) n (i.castLE (by decide))≤14*δ):
    2/5≤FiveGram.coreReads (SeparableLogisticShiftedScale.frame δ r β κ) n 2:=by
  let f:=SeparableLogisticShiftedScale.frame δ r β κ
  have bounds:=shape.bounds B K
  have box:=shape.base_box B K
  have a:f.a=1-δ:=rfl
  have apos:0≤f.a:=by rw [a];linarith only [shape.tiny]
  have au:f.a≤1:=by rw [a];linarith only [shape.pos]
  have bp:(99:ℝ)/100≤f.b:=box.1.1
  have bu:f.b≤1:=box.1.2
  have kp:6≤f.k:=box.2.1
  have ku:f.k≤8:=box.2.2
  have ap:0≤f.b+f.k*f.a:=by nlinarith only [mul_nonneg (by linarith only [kp]:0≤f.k) apos,bp]
  have cap:f.b+f.k*f.a≤9:=by linarith only [mul_le_mul_of_nonneg_left au (by linarith only [kp]:0≤f.k),bu,ku]
  have vp:0<v:=by by_contra! h;nlinarith only [mul_nonpos_of_nonneg_of_nonpos shape.pos.le h,shape.normal,shape.tiny]
  have fsv:(46:ℝ)/100≤f.s*v:=bounds.2.1
  have sp:0≤f.s:=by by_contra! h;nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.le vp.le,fsv]
  have s0:FiveGram.coreReads f n 0≤14*δ:=small 0
  have s1:FiveGram.coreReads f n 1≤14*δ:=small 1
  rw [helperBalance]
  change 2/5≤f.s*n 2-(f.b+f.k*f.a)*FiveGram.coreReads f n 0-f.k*FiveGram.coreReads f n 1
  nlinarith only [mul_le_mul_of_nonneg_left helper sp,fsv,mul_le_mul_of_nonneg_left s0 ap,
    mul_le_mul_of_nonneg_left s1 (by linarith only [kp]:0≤f.k),
    mul_le_mul_of_nonneg_right cap shape.pos.le,mul_le_mul_of_nonneg_right ku shape.pos.le,shape.tiny]

lemma helperCount {K P J:ℕ} {w:Model K P J} {τ t:ℝ} (window:OneLink.Window w τ t)
    (N m:ℤ) (burn:ℕ) (jp:0<J)
    (live:∀l<burn,SeparableLogisticMixedBurn.Good N (Startup.integerState N l))
    (stop:SeparableLogisticMixedBurn.terminal N (Startup.integerState N burn))
    (d:ℕ) (post:burn+1≤d):
    (N:ℝ)/2≤OneLinkPhysical.coefficients w N m burn d 2:=by
  have entry:=burn_counts w N m burn jp live burn le_rfl
  have base:OneLinkPhysical.coefficients w N m burn (burn+1) 2=(N:ℝ)/2:=by
    rw [entry];change (((Startup.integerState N burn).v:ℤ):ℝ)/2=_;rw [stop.2.2]
  have step:Monotone fun u=>OneLinkPhysical.coefficients w N m burn u 2:=by
    apply monotone_nat_of_le_succ
    intro i
    have p:0≤OneLinkFamily.amount w (OneLinkVisits.label N m burn i 2):=by
      cases lab:OneLinkVisits.label (K:=K) (P:=P) (J:=J) N m burn i (2:Fin 5) with
      | half=>norm_num [OneLinkFamily.amount]
      | sat side=>cases side <;> norm_num [OneLinkFamily.amount]
      | gate a=>exact (show 0≤w.b*SeparableLogisticMixedPivots.lower w.δ P/8192 by exact div_nonneg (mul_nonneg window.checked.bp.le window.checked.positive.le) (by norm_num)).trans (OneLink.amp window a).1
    simpa only [OneLinkPhysical.coefficients,Finset.sum_range_succ,le_add_iff_nonneg_right] using p
  rw [←base];exact step post

lemma linkBound {N j y z:ℝ} (np:100≤N) (jp:1≤j) (js:j≤N) (mj:(10:ℝ)^100≤N*j)
    (ys:y∈Set.Icc (0:ℝ) (1/64)) (zs:z∈Set.Icc (0:ℝ) (1/64)):
    OneLinkScale.slope N j y z/j≤1/(10:ℝ)^50:=by
  let V:=OneLinkScale.slope N j y z
  let b:=V/j
  have jo:0<j:=by linarith only [jp]
  have res:=OneLinkScale.resources np jo js mj ys zs
  have e:b*j=V:=div_mul_cancel₀ _ jo.ne'
  have p:0<b:=div_pos res.1 jo
  have one:(1:ℝ)≤j*N:=one_le_mul_of_one_le_of_one_le jp (by linarith only [np])
  have ub:V*b*N≤1/10^100:=res.2.2.2.2.1
  change b≤1/10^50
  rw [←e] at ub
  by_contra! bad
  nlinarith only [mul_le_mul_of_nonneg_left one (sq_nonneg b),ub,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1/10^50) bad]

lemma realHelper {L H v u b e f:ℝ} (scale:1/(10:ℝ)^9≤L) (old:2/5≤H)
    (tiny:b≤1/(10:ℝ)^50) (s:|u|≤3) (r:|v|≤2) (ab:|e|≤10*b) (fb:|f|≤10*b):
    1/(10:ℝ)^10≤L*H+u*e+v*f:=by
  have c:=abs_le.mp ((abs_mul u e).trans_le (mul_le_mul s ab (abs_nonneg _) (by norm_num)))
  have d:=abs_le.mp ((abs_mul v f).trans_le (mul_le_mul r fb (abs_nonneg _) (by norm_num)))
  have floor:=mul_le_mul scale old (by norm_num : (0:ℝ)≤2/5) (by linarith only [scale] : 0≤L)
  linarith only [floor,c.1,d.1,tiny]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkMotion

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical
open SeparableLogisticGuardedRun (Run guard)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticPivotClock (length)
open SeparableLogisticNominalScores (matrix amount)
open SeparableLogisticClippedResidual (error)
variable {K P J:ℕ}
noncomputable section
lemma prefixGuard (w:Model K P J) {N m:ℤ} {b u:ℕ} (jp:0<J) {lo gap:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (R:Run w.gates.source w.δ w.r w.a lo gap (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (lt:code (K:=K) (P:=P) (J:=J) b u<length b K P) (i:Fin 3):
    guard w.gates.source gap (FiveGram.coreReads
      (SeparableLogisticShiftedScale.frame w.δ w.r w.gates.source.β w.gates.source.κ)
      (coefficients w N m b u) (i.castLE (by decide))) (stream N b (code (K:=K) (P:=P) (J:=J) b u) i):=by
  let G:=matrix w.δ w.r w.gates.source
  let a:Fin (length b K P)→Fin 3→ℝ:=fun t l=>source w N b t l
  let d:=code (K:=K) (P:=P) (J:=J) b u
  have eq (e:ℕ) (cap:e≤length b K P):
      (∑l:Fin 3,w.compressedCounts N b e l*G l i)=error G a e i:=by
    induction e with
    | zero=>simp [Model.compressedCounts,error]
    | succ e ih=>
      let t:Fin (length b K P):=⟨e,cap⟩
      simp only [Model.compressedCounts,add_mul,Finset.sum_add_distrib,ih (Nat.le_of_lt cap)]
      exact (SeparableLogisticClippedResidual.error_step G a t i).symm
  have g:= (SeparableLogisticGuardedRun.certify R ⟨d,lt⟩).1 i
  change guard _ _ (error G a d i) _ at g
  rw [←eq d lt.le] at g
  have sumEq:(∑l:Fin 3,w.compressedCounts N b d l*G l i)=
      ∑l:Fin 3,coefficients w N m b u (l.castLE (by decide))*G l i:= by
    apply Finset.sum_congr rfl;intro l _
    rw [compressed w N m b u jp l]
  rw [sumEq] at g
  convert g using 2
  fin_cases i <;> simp [FiveGram.coreReads,G,matrix,SeparableLogisticMixedRows.gram,Fin.sum_univ_succ] <;> ring
lemma pivot (w:Model K P J) {N m:ℤ} {b:ℕ} (jp:0<J) {lo gap:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (R:Run w.gates.source w.δ w.r w.a lo gap (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (k:Fin K) (a:SeparableLogisticMixedPivots.Gate P):
    FiveGram.coreReads (SeparableLogisticShiftedScale.frame w.δ w.r w.gates.source.β w.gates.source.κ)
      (coefficients w N m b (OneLinkVisits.coreDate J b k a)) ((SeparableLogisticPivotClock.location a).2.castLE (by decide))
    =SeparableLogisticShiftedCalibration.gateLog (w.gates.source.inputs k) a:=by
  let s:= (SeparableLogisticPivotClock.slot b (k,a)).1
  have atSlot:code (K:=K) (P:=P) (J:=J) b (OneLinkVisits.coreDate J b k a)=s.val:=
    OneLinkClock.compressed _ (OneLinkClock.strict P J (b+1) jp) _ _ s.isLt.le
  have rd:=prefixGuard (m:=m) w jp R (atSlot.trans_lt s.isLt) (SeparableLogisticPivotClock.location a).2
  rw [atSlot,Shooting.old_gate N b k a] at rd;exact rd

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (atTime)
open OneLinkVisits (coreDate)
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
variable {δ r j c B:ℝ} {N m:ℤ} {b:ℕ}
noncomputable section
lemma physicalViews (x:X δ N j) (h:Hardware δ r N j c) (t:ℕ):
    let w:=physical δ r N j x
    let v:=slope N j x
    let n:=OneLinkPhysical.coefficients w N m b t
    let old:=FiveGram.coreReads (Shooting.projected δ r x) n
    let L:=multiplier δ r N j c x
    let z:=atTime w N m b t
    let f:=score δ r j c N m b x t
    f 0=L*old 0-v*avg z ∧ f 1=L*old 1 ∧
    f 2=L*old 2+(-2+17*v/8)*avg z+w.h/(1-w.Kx)*skew z ∧ f 3=z.p ∧ f 4=z.m:=by
  intro w v n old L z f
  have kp:0<j:=by linarith only [h.sweep]
  have ku:w.Kx<1:=by change 1/j<1;apply (div_lt_iff₀ kp).mpr;linarith only [h.sweep]
  have bv:w.b=w.Kx*v:=by change v/j=1/j*v;ring
  have gv:w.g=w.Kx*(-2+17*v/8):=by change (-2+17*v/8)/j=(1/j)*(-2+17*v/8);ring
  have view:=OneLinkMotion.views bv gv ku (Shooting.projected δ r x) L n
  have eq (i:Fin 5):f i=OneLinkMotion.readout (Shooting.projected δ r x) L w.Kx v (-2+17*v/8) w.h n i:=
    OneLinkMotion.actual _ _ _ _ _ _ _ _ _ _ (sub_pos.mpr ku).ne'
  simp only [eq];exact view

lemma coreRun (x:X δ N j) (h:Hardware δ r N j c) (M:Matches x r c B m b)
    (nn:100000≤N) (stop:SeparableLogisticMixedBurn.terminal N (Startup.integerState N b))
    (live:∀i<b,SeparableLogisticMixedBurn.Good N (Startup.integerState N i) ∧ ¬SeparableLogisticMixedBurn.terminal N (Startup.integerState N i)):
    let w:=physical δ r N j x
    let m0:=lower δ (pairs δ 16384)
    SeparableLogisticGuardedRun.Run w.gates.source δ r ((N:ℝ)/2) m0 (2*(m0/8))
      (SeparableLogisticClockAddress.stream N b) 0 (SeparableLogisticPivotClock.length b (epochs δ) (pairs δ 16384)) ⟨0,0,0⟩ (w.gates.source.state δ r ((N:ℝ)/2) 0):=by
  intro w m0
  have kp:0<epochs δ:=by
    by_contra! z
    have Z:epochs δ=0:=Nat.eq_zero_of_not_pos (not_lt.mpr z)
    have k:=(SeparableLogisticThreeSampleTime.rounds h.core.pos h.core.tiny).1
    rw [Z] at k;norm_num at k
  exact SeparableLogisticGuardedPath.complete_of_start nn stop live h.core h.time kp (Shooting.gates x).source
    (Shooting.gateFit x h.time.noise.le).core (start_core h M)
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (atTime)
open OneLinkVisits (coreDate auxDate address)
open SeparableLogisticThreeSampleTime (epochs pairs)
open SeparableLogisticMixedPivots (Gate)
variable {δ r j c B:ℝ}
noncomputable section
def Used {K P J:ℕ}:Pivot K P J→Prop
  | .aux _ s _ _=>ExpandedClock.rank (ExpandedClock.rankRow s) true=s
  | _=>True

lemma rawProper (D:Design c j) (x:X D.δ D.N j) {B:ℝ}
    (M:Matches x D.r c B (OneLinkMotion.multiplierIndex D.N j) D.burn)
    (p:F D.δ j) (used:Used p):
    let a:=address D.burn p
    score D.δ D.r j c D.N (OneLinkMotion.multiplierIndex D.N j) D.burn x a.1 a.2=prescribed D.δ D.r j c D.N x p:=by
  let w:=physical D.δ D.r D.N j x
  let m:=OneLinkMotion.multiplierIndex D.N j
  let v:=slope D.N j x
  let b:=D.burn
  let f:=Shooting.projected D.δ D.r x
  let L:=multiplier D.δ D.r D.N j c x
  let h:=D.hw
  have u0:0<j:=by linarith only [h.sweep]
  have jp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity)
  have pp:0<pairs D.δ 16384:=Nat.ceil_pos.mpr (by positivity [h.core.pos])
  have kp:0<w.Kx:=one_div_pos.mpr u0
  have ku:w.Kx<1:=by change 1/j<1;apply (div_lt_iff₀ u0).mpr;linarith only [h.sweep]
  have bv:w.b/w.Kx=v:=by change (v/j)/(1/j)=v;field_simp
  have gv:w.g/w.Kx= -2+17*v/8:=by change ((-2+17*v/8)/j)/(1/j)=_;field_simp
  have E:=OneLinkMotion.entrance x h M (fun i hi=>(D.live i hi).1) D.term
  have R:=coreRun x h M D.ni D.term D.live
  have vis (t:ℕ):=physicalViews (m:=m) (b:=b) x h t
  have reg (k:Fin (epochs D.δ)) (i:Fin (pairs D.δ 16384)):=OneLinkMotion.regular w D.N m b pp jp kp ku E k i
  have tail (k:Fin (epochs D.δ)):=OneLinkMotion.visits_tail w D.N m b k pp jp kp ku (OneLinkMotion.epoch w D.N m b pp jp kp ku E _ (by omega))
  cases p with
  | core k g=>
    let T:=coreDate (sweepLength j) b k g
    let n:=OneLinkPhysical.coefficients w D.N m b T
    have value:=OneLinkPhysical.pivot (m:=m) w jp R k g
    change FiveGram.coreReads f n _=_ at value
    have V:=vis T
    cases g with
    | pair i side=>
      cases side
      · change score D.δ D.r j c D.N m b x T 1=L*_+0
        erw [V.2.1,add_zero,value];rfl
      · change score D.δ D.r j c D.N m b x T 0=L*_+(- (w.b/w.Kx)*avg (OneLink.atInner w k i 0))
        erw [V.1,(reg k i).2,bv,value];dsimp only [L,v,w,physical];ring
    | initial=>
      have H:= (tail k).2.1
      rw [←(OneLinkMotion.tailDates (P:=pairs D.δ 16384) (J:=sweepLength j) b k).1] at H
      change score D.δ D.r j c D.N m b x T 0=L*_+(-(w.b/w.Kx)*avg _)
      erw [V.1,H,bv,value];dsimp only [L,v,w,physical];ring
    | third=>
      have H:=(tail k).2.2.1
      rw [←(OneLinkMotion.tailDates (P:=pairs D.δ 16384) (J:=sweepLength j) b k).2] at H
      change score D.δ D.r j c D.N m b x T 2=L*_+oldCorrection w.Kx (w.g/w.Kx) w.h _
      erw [V.2.2.1,H,gv,value];dsimp only [oldCorrection,L,v,w,physical];ring
  | joint k side=>
    let t:=coreDate (sweepLength j) b k (.third:Gate (pairs D.δ 16384))
    have H:=(tail k).2.2.1
    rw [←(OneLinkMotion.tailDates (P:=pairs D.δ 16384) (J:=sweepLength j) b k).2] at H
    cases side
    · change score D.δ D.r j c D.N m b x t 4=(w.gates.mid k).m
      erw [(vis t).2.2.2.2,H]
    · change score D.δ D.r j c D.N m b x t 3=(w.gates.mid k).p
      erw [(vis t).2.2.2.1,H]
  | aux k s d side=>
    let i:=ExpandedClock.rankRow s
    let t:=auxDate b k i d side
    have H:=(reg k i).1 d side
    change ExpandedClock.rank i true=s at used
    cases side
    · change score D.δ D.r j c D.N m b x (auxDate b k i d false) 4=w.gates.smallRead k s d false
      erw [(vis (auxDate b k i d false)).2.2.2.2,H,←used]
      simp [OneLinkMotion.chart,back,OneLink.packet,OneLink.blockAt,blockAt,d.isLt]
    · change score D.δ D.r j c D.N m b x (auxDate b k i d true) 3=w.gates.smallRead k s d true
      erw [(vis (auxDate b k i d true)).2.2.2.1,H,←used]
      simp [OneLinkMotion.chart,beforeFirst,OneLink.packet,OneLink.blockAt,blockAt,d.isLt]
lemma properSigmoid (D:Design c j) (x:X D.δ D.N j) {B:ℝ} (bp:0<B)
    (M:Matches x D.r c B (OneLinkMotion.multiplierIndex D.N j) D.burn)
    (p:F D.δ j) (used:Used p):
    let m:=OneLinkMotion.multiplierIndex D.N j
    let a:=address D.burn p
    let raw:=score D.δ D.r j c D.N m D.burn x a.1 a.2
    Real.sigmoid (-(B*(raw+err D.δ D.r j c B D.N m D.burn x p)))=
      OneLink.weight (physical D.δ D.r D.N j x) p:=by
  intro m a raw
  have q:=rawProper D x M p used
  let w:=physical D.δ D.r D.N j x
  change raw=prescribed D.δ D.r j c D.N x p at q
  rw [q,matched_read D.hw M]
  have W:=(hardware D.hw x).2.2.2.2.2.2.2
  have bounds:=OneLink.amp W p
  exact SeparableLogisticShiftedCalibration.inverse bp ⟨(by positivity [W.checked.bp,W.checked.positive] : 0<w.b*SeparableLogisticMixedPivots.lower D.δ (pairs D.δ 16384)/8192).trans_le bounds.1,bounds.2.1.trans_lt (by norm_num)⟩

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
