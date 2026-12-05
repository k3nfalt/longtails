import LongTails.Proofs.SeparableLogisticOneLink.Launch

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical
open SeparableLogisticClockAddress (stream)
open SeparableLogisticNominalScores (matrix)
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticPivotClock (length slot location)
open OneLinkVisits (coreDate leftTick)
variable {K P J:ℕ}
noncomputable section
def oldRead (w:Model K P J) (N:ℤ) (b t:ℕ) (i:Fin 3):=∑l:Fin 3,
  w.compressedCounts N b t l*matrix w.δ w.r w.gates.source l i
lemma atRead (w:Model K P J) (N m:ℤ) (b t:ℕ) (jp:0<J) (i:Fin 3):
    FiveGram.coreReads (SeparableLogisticShiftedScale.frame w.δ w.r w.gates.source.β w.gates.source.κ)
      (coefficients w N m b t) (i.castLE (by decide))=oldRead w N b (code (K:=K) (P:=P) (J:=J) b t) i:=by
  unfold oldRead
  simp_rw [←compressed w N m b t jp]
  fin_cases i <;> simp [FiveGram.coreReads,matrix,SeparableLogisticMixedRows.gram,Fin.sum_univ_succ] <;> ring
lemma nextRead (w:Model K P J) (N:ℤ) (b t:ℕ) (i:Fin 3):
    oldRead w N b (t+1) i=oldRead w N b t i+∑l:Fin 3,source w N b t l*matrix w.δ w.r w.gates.source l i:=by
  simp [oldRead,Model.compressedCounts,source,add_mul,Finset.sum_add_distrib]
lemma oldPivot (w:Model K P J) (N:ℤ) (b:ℕ) (jp:0<J) {lo gap:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (R:SeparableLogisticGuardedRun.Run w.gates.source w.δ w.r w.a lo gap (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (k:Fin K) (g:Gate P):
    oldRead w N b (slot b (k,g)).1.val (location g).2=SeparableLogisticShiftedCalibration.gateLog (w.gates.source.inputs k) g:=by
  have atSlot:code (K:=K) (P:=P) (J:=J) b (coreDate J b k g)=(slot b (k,g)).1.val:=
    OneLinkClock.compressed _ (OneLinkClock.strict P J (b+1) jp) _ _ (slot b (k,g)).1.isLt.le
  have q:=pivot (m:=0) w jp R k g
  rw [atRead w N 0 b _ jp,atSlot] at q
  exact q
lemma pairStep (w:Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (i:Fin P) (side:Bool) (l:Fin 3):
    let g:=Gate.pair i side
    let t:=(slot b (k,g)).1.val
    oldRead w N b (t+1) l=oldRead w N b t l+w.coreWeight k g*matrix w.δ w.r w.gates.source (location g).2 l:=by
  intro g t
  have atSlot:stream N b t=SeparableLogisticPivotActions.read N (.pair k i side):=by
    change stream N b (SeparableLogisticPivotClock.offset b P k+(location (.pair i side)).1)=_
    rw [SeparableLogisticClockAddress.at_block N k _ (SeparableLogisticPivotClock.location_lt _),SeparableLogisticPivotClock.pair_at]
  rw [nextRead]
  cases side <;> simp [source,atSlot,Fin.sum_univ_succ,SeparableLogisticPivotActions.read,SeparableLogisticNominalScores.amount,Model.coreWeight,g,location] <;> exact Or.inl rfl
lemma pairSmall (w:Model K P J) (N:ℤ) (b:ℕ) (jp:0<J) {lo gap τ t:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (R:SeparableLogisticGuardedRun.Run w.gates.source w.δ w.r w.a lo gap (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (W:OneLink.Window w τ t) (k:Fin K) (i:Fin P):
    let u:=leftTick b k i
    (∀l:Fin 2,oldRead w N b u (l.castLE (by decide))≤14*w.δ) ∧
      ∀l:Fin 2,oldRead w N b (u+1) (l.castLE (by decide))≤14*w.δ:=by
  intro u
  let a:=w.coreWeight k (.pair i true)
  let G:=matrix w.δ w.r w.gates.source
  have x:=oldPivot w N b jp R k (.pair i true)
  have y:=oldPivot w N b jp R k (.pair i false)
  have qa (l:Fin 3):=pairStep w N b k i true l
  have eq:(slot b (k,.pair i false)).1.val=u+1:=by
    dsimp [slot,location,u,leftTick];omega
  change oldRead w N b u 0=(w.gates.source.inputs k).pair₁ i at x
  change oldRead w N b (slot b (k,.pair i false)).1.val 1=(w.gates.source.inputs k).pair₂ i at y
  rw [eq] at y
  have dx:oldRead w N b (u+1) 0=oldRead w N b u 0+a*G 0 0:=qa 0
  have dy:oldRead w N b (u+1) 1=oldRead w N b u 1+a*G 0 1:=qa 1
  have win:=W.checked
  have limits:=win.fit.core.2.2.2 k
  have xsmall:=abs_le.mp (limits.2.2.2 i)
  have ysmall:=abs_le.mp (limits.2.2.1 i)
  change -τ≤(w.gates.source.inputs k).pair₁ i ∧ (w.gates.source.inputs k).pair₁ i≤τ at xsmall
  change -τ≤(w.gates.source.inputs k).pair₂ i ∧ (w.gates.source.inputs k).pair₂ i≤τ at ysmall
  have pos:0<w.δ:=win.scale.pos
  have al:a≤13*w.δ:=by
    have h:=LaunchContraction.pair_small win k (ExpandedClock.rank i true)
    simpa [a,Model.block,blockAt,OneLink.regular,Model.coreWeight,ExpandedClock.rankRow_rank,ExpandedClock.rankFirst_rank] using h
  have an:0≤a:=(win.positive.le.trans (weightRange win.scale win.time w.gates win.fit.core k (.pair i true)).1)
  have unit:=SeparableLogisticNominalScores.unit win.scale w.gates.source win.fit.core
  have ea:=mul_le_mul_of_nonneg_left (abs_le.mp (unit 0 1)).1 an
  have eb:=mul_le_mul_of_nonneg_left (abs_le.mp (unit 0 0)).2 an
  change a*(-1)≤a*G 0 1 at ea
  change a*G 0 0≤a*1 at eb
  have tcap:τ≤w.δ/2^20:=win.time.small
  constructor <;> intro l <;> fin_cases l
  · change oldRead w N b u 0≤_;linarith only [x,xsmall.2,tcap,pos]
  · change oldRead w N b u 1≤_;linarith only [y,dy,ea,al,ysmall.2,tcap,pos]
  · change oldRead w N b (u+1) 0≤_;linarith only [x,dx,eb,al,xsmall.2,tcap,pos]
  · change oldRead w N b (u+1) 1≤_;linarith only [y,ysmall.2,tcap,pos]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical
open SeparableLogisticClockAddress (stream)
open SeparableLogisticPivotClock (length slot location)
open OneLinkVisits (leftTick auxDate coreDate)
variable {K P J:ℕ}
noncomputable section
lemma microOld (w:Model K P J) (N:ℤ) (b:ℕ) {lo gap τ t:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (R:SeparableLogisticGuardedRun.Run w.gates.source w.δ w.r w.a lo gap (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (W:OneLink.Window w τ t) (k:Fin K) (i:Fin P) (j:Fin J) (side:Bool):
    let z:=auxDate b k i j side
    let u:=code (K:=K) (P:=P) (J:=J) b z
    let e:=leftTick b k i
    (∀l:Fin 2,oldRead w N b u (l.castLE (by decide))≤14*w.δ) ∧
      oldRead w N b e 0≤oldRead w N b u 0 ∧
      (OneLinkVisits.atOld (K:=K) (P:=P) (J:=J) N b z=none → gap≤oldRead w N b u 1):=by
  intro z u e
  have jp:0<J:=(Nat.zero_le j.val).trans_lt j.isLt
  have lt:=OneLinkVisits.leftBound b k i
  have F:=OneLinkVisits.outPair N b k i j side
  rcases F with ⟨_,eq⟩|⟨o,oi,present,eq⟩
  · change u=e at eq;rw [eq]
    refine ⟨(pairSmall w N b jp R W k i).1,le_rfl,?_⟩
    intro _
    have atSlot:stream N b e=SeparableLogisticPivotActions.read N (.pair k i true):=by
      change stream N b (SeparableLogisticPivotClock.offset b P k+(location (.pair i true)).1)=_
      rw [SeparableLogisticClockAddress.at_block N k _ (SeparableLogisticPivotClock.location_lt _),SeparableLogisticPivotClock.pair_at]
    have H:=prefixGuard (m:=0) w jp R (u:=z) (eq.trans_lt lt) (1:Fin 3)
    rw [atRead w N 0 b z jp,show code (K:=K) (P:=P) (J:=J) b z=e from eq,atSlot] at H
    exact H
  · have odef:leftTick b k o+1=e-1:=by dsimp [leftTick,e];have :=o.isLt;omega
    have p:e>0:=by dsimp [e,leftTick,SeparableLogisticPivotClock.offset];omega
    change u=e-1 at eq
    have ue:u=leftTick b k o+1:=eq.trans odef.symm
    refine ⟨ue ▸ (pairSmall w N b jp R W k o).2,?_,fun h=>by rw [h] at present;contradiction⟩
    have D:=pairStep w N b k o false 0
    have q:(slot b (k,.pair o false)).1.val=u:=by dsimp [slot,location,leftTick] at ue ⊢;omega
    dsimp only at D
    rw [q] at D
    have neu:u+1=e:=by omega
    rw [neu] at D
    have wt:0≤w.coreWeight k (.pair o false):=W.checked.positive.le.trans (weightRange W.checked.scale W.checked.time w.gates W.checked.fit.core k (.pair o false)).1
    change oldRead w N b e 0=oldRead w N b u 0+w.coreWeight k (.pair o false)*(-(1-w.δ)) at D
    have tiny:w.δ≤1/10^7:=W.checked.scale.tiny
    linarith only [D,mul_nonpos_of_nonneg_of_nonpos wt (by linarith only [tiny]:-(1-w.δ)≤0)]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex atTime)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
open SeparableLogisticMixedPivots (lower)
variable {c j B:ℝ}
noncomputable section
lemma properSize (D:Design c j) (x:X D.δ D.N j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn) (p:F D.δ j) (h:Used p):
    let a:=OneLinkVisits.address D.burn p
    |score D.δ D.r j c D.N (multiplierIndex D.N j) D.burn x a.1 a.2|≤1/resolution D.N j:=by
  intro a
  rw [rawProper D x M p h]
  have eq:=matched_read D.hw M p
  have t:=target_bound (m:=multiplierIndex D.N j) D.hw hot D.high x p
  have neq:prescribed D.δ D.r j c D.N x p=target D.δ D.r j c B D.N (multiplierIndex D.N j) D.burn x p:=by dsimp only [target];linarith only [eq]
  rw [neq];exact t.1

lemma safeHelper (D:Design c j) (x:X D.δ D.N j) (t:ℕ)
    (old:2/5≤FiveGram.coreReads (Shooting.projected D.δ D.r x)
      (OneLinkPhysical.coefficients (physical D.δ D.r D.N j x) D.N (multiplierIndex D.N j) D.burn t) 2)
    (Y: let w:=physical D.δ D.r D.N j x
        let z:=atTime w D.N (multiplierIndex D.N j) D.burn t
        |z.p|≤10*w.b ∧ |z.m|≤10*w.b):
    2/resolution D.N j≤score D.δ D.r j c D.N (multiplierIndex D.N j) D.burn x t 2:=by
  let w:=physical D.δ D.r D.N j x
  let z:=atTime w D.N (multiplierIndex D.N j) D.burn t
  let v:=slope D.N j x
  have u:=room D.hw x
  have A:=hardware D.hw x
  have W:=A.2.2.2.2.2.2.2.checked
  have sm:=OneLinkMotion.linkBound D.hw.size (by linarith only [D.hw.sweep]) D.hw.fit D.hw.raw (Shooting.launch_range x true) (Shooting.launch_range x false)
  change w.b≤1/(10:ℝ)^50 at sm
  have hk:|w.h/(1-w.Kx)|≤2:=by
    have ku:w.Kx≤1/2:=u.2.1
    rw [abs_div,abs_of_pos (by linarith only [ku]:0<1-w.Kx),div_le_iff₀ (by linarith only [ku])]
    have hh:|w.h|≤w.Kx:=u.2.2.2.2.2.1
    linarith only [hh,ku]
  have hz:=avg_skew Y.1 Y.2
  have r:=OneLinkMotion.realHelper A.1 old sm (by exact (u.2.2.2.2.1.trans (by norm_num)):|-2+17*v/8|≤3) hk hz.1 hz.2
  have eq:=(physicalViews (m:=multiplierIndex D.N j) (b:=D.burn) x D.hw t).2.2.1
  rw [eq]
  refine le_trans ?_ r
  have np:(100:ℝ)≤D.N:=D.hw.size
  have js:=D.hw.sweep
  have nq:100^2≤(D.N:ℝ)^2:=pow_le_pow_left₀ (by norm_num) np 2
  have q:(10:ℝ)^12≤resolution D.N j:=by dsimp [resolution];nlinarith only [mul_le_mul nq js (by norm_num) (sq_nonneg (D.N:ℝ))]
  rw [div_le_div_iff₀ (by linarith only [q]) (by positivity)]
  linarith only [q]
lemma pairedHelper (D:Design c j) (x:X D.δ D.N j) (t:ℕ) (post:D.burn+1≤t)
    (small:let w:=physical D.δ D.r D.N j x
       let u:=OneLinkPhysical.code (K:=epochs D.δ) (P:=pairs D.δ 16384) (J:=sweepLength j) D.burn t
       ∀l:Fin 2,OneLinkPhysical.oldRead w D.N D.burn u (l.castLE (by decide))≤14*D.δ)
    (Y:let w:=physical D.δ D.r D.N j x
       let z:=atTime w D.N (multiplierIndex D.N j) D.burn t
       |z.p|≤10*w.b ∧ |z.m|≤10*w.b):
    2/resolution D.N j≤score D.δ D.r j c D.N (multiplierIndex D.N j) D.burn x t 2:=by
  let w:=physical D.δ D.r D.N j x
  let n:=OneLinkPhysical.coefficients w D.N (multiplierIndex D.N j) D.burn t
  have W:=(hardware D.hw x).2.2.2.2.2.2.2
  have zero:0<j:=by linarith only [D.hw.sweep]
  have jp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity)
  have cnt:=OneLinkMotion.helperCount W D.N (multiplierIndex D.N j) D.burn jp (fun i g=>(D.live i g).1) D.term t post
  apply safeHelper D x t _ Y
  let inside:=W.checked.fit.core
  apply OneLinkMotion.helperFloor D.hw.core inside.1 inside.2.1 n cnt
  intro l
  have eq:=OneLinkPhysical.atRead w D.N (multiplierIndex D.N j) D.burn t jp (l.castLE (by decide))
  exact eq.symm ▸ small l
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLink
open SeparableLogisticMixedPivots (lower)
variable {K P J:ℕ} {w:Model K P J} {τ t:ℝ}
noncomputable section
lemma microCoordinates (W:Window w τ t) (k:Fin K) (i:Fin P) (j:Fin J) (side:Bool):
    let s:=OneLinkMotion.chart w k i j side
    let d:=w.b*lower w.δ P/8192
    |s.p|≤10*w.b ∧ |s.m|≤10*w.b ∧ d/2≤(if side then s.m else s.p):=by
  intro s d
  let a:=packet w k i
  let z:=atInner w k i j
  let l:=a.left j
  let r:=a.right j
  let v:=second w.q z l r
  have c:0≤l ∧ l≤t:=by simpa [l,a,packet,blockAt,SeparableLogisticNestedPair.blockAt,j.isLt,regular] using W.checked.fit.micro k (ExpandedClock.rank i true) j true
  have e:0≤r ∧ r≤t:=by simpa [r,a,packet,blockAt,SeparableLogisticNestedPair.blockAt,j.isLt,regular] using W.checked.fit.micro k (ExpandedClock.rank i true) j false
  have bounds: d≤v ∧ v≤5*w.b:=(windowCharts W).2 k i j j.isLt |>.2.2
  have dh:0≤d:=by dsimp only [d];exact div_nonneg (mul_nonneg W.checked.bp.le W.checked.positive.le) (by norm_num)
  have bp:0<w.b:=W.checked.bp
  have tu:t≤w.b:=by
    have thin:=W.checked.heat
    have cap:lower w.δ P≤1:=by
      have a:0≤1-w.δ:=by have g:w.δ≤1/10^7:=W.checked.scale.tiny;linarith
      have lim:(1-w.δ)^2≤1:=by have hp:0<w.δ:=W.checked.scale.pos;nlinarith only [mul_nonneg hp.le (show 0≤2-w.δ by linarith only [a])]
      have upper:=pow_le_one₀ (sq_nonneg (1-w.δ)) lim (n:=P)
      have wp:0≤w.δ:=W.checked.scale.pos.le
      dsimp [lower]
      nlinarith only [mul_le_mul_of_nonneg_right upper wp,a]
    change 65536*t≤w.b*lower w.δ P at thin
    linarith only [thin,mul_le_mul_of_nonneg_left cap bp.le,W.checked.tiny]
  have qlo:1/2≤w.q:=by have h:w.Kx≤1/10:=W.checked.ku;change 1/2≤1-2*w.Kx;linarith
  have qhi:w.q≤1:=by have h:0<w.Kx:=W.checked.kp;change 1-2*w.Kx≤1;linarith
  have v0:0≤v:=dh.trans bounds.1
  have ub:=mul_le_mul_of_nonneg_right qhi v0
  have low:=mul_le_mul_of_nonneg_right qlo v0
  cases side
  · change |l+w.q*v|≤_ ∧ |r|≤_ ∧ _≤l+w.q*v
    rw [abs_of_nonneg (by nlinarith only [low,c.1,v0]),abs_of_nonneg e.1]
    refine ⟨by linarith only [c.2,tu,ub,bounds.2,bp],by linarith only [e.2,tu,bp],by linarith only [bounds.1,low,c.1]⟩
  · have eq: (beforeFirst w.q z l).m=r+v:=by dsimp [beforeFirst,v,second];ring
    change |l|≤_ ∧ |(beforeFirst w.q z l).m|≤_ ∧ _≤(beforeFirst w.q z l).m
    rw [eq,abs_of_nonneg c.1,abs_of_nonneg (add_nonneg e.1 v0)]
    exact ⟨by linarith only [c.2,tu,bp],by linarith only [e.2,tu,bounds.2,bp],by linarith only [bounds.1,dh,e.1]⟩

lemma microRise (W:Window w τ t) {v:ℝ} (bv:w.b=w.Kx*v) (k:Fin K) (i:Fin P) (j:Fin J) (side:Bool):
    -v*avg (atInner w k i 0)+w.b*(w.b*lower w.δ P/8192)≤-v*avg (OneLinkMotion.chart w k i j side):=by
  let a:=packet w k i
  let s:=shift (w.b*a.dose) (entered w.b a (after w (k.val*P+i.val)))
  let d:=w.b*lower w.δ P/8192
  have bp:0<w.b:=W.checked.bp
  have dn:0≤d:=div_nonneg (mul_nonneg bp.le W.checked.positive.le) (by norm_num)
  have ku:w.Kx<1:=by have g:w.Kx≤1/10:=W.checked.ku;linarith
  have guard:=oldGuard W.checked.kp ku dn bp.le (show w.Kx*(-v)+0≤ -w.b by rw [bv];simp) (show w.Kx*(-v)-0≤ -w.b by rw [bv];simp) s a.left a.right J 0
    (fun n hn=>⟨((windowCharts W).2 k i n hn).1,((windowCharts W).2 k i n hn).2.2.1⟩) j j.isLt
  cases side
  · simpa [oldCorrection,OneLinkMotion.chart,atInner,rewind,s,a,walk,d,regular,Model.q] using guard.2
  · simpa [oldCorrection,OneLinkMotion.chart,atInner,rewind,s,a,walk,d,regular,Model.q] using guard.1
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLink

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex atTime)
open OneLinkVisits (coreDate auxDate leftTick)
open OneLinkPhysical (oldRead code)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
open SeparableLogisticMixedPivots (lower)
variable {c j B:ℝ}
noncomputable section
lemma originalRoom (D:Design c j) (x:X D.δ D.N j):
    let L:=multiplier D.δ D.r D.N j c x
    let v:=slope D.N j x
    let w:=physical D.δ D.r D.N j x
    2/resolution D.N j+10*v*w.b≤L*(2*(lower D.δ (pairs D.δ 16384)/8)):=by
  intro L v w
  have Z:=hardware D.hw x
  have heat:=Z.2.2.2.2.2.1
  have tax:=Z.2.2.2.2.1
  let R:=SeparableLogisticThreeSampleTime.tail D.δ 16384
  change 16/resolution D.N j≤L*(R*D.δ/2^20) at heat
  change 12*v*w.b≤L*(R*D.δ/2^20) at tax
  change _≤L*(2*((R*D.δ/3)/8))
  have hb:0<resolution D.N j:=by have h:=Z.2.2.1;linarith only [h]
  have vc:0≤v:= (room D.hw x).2.2.1
  have wb:0≤w.b:=Z.2.2.2.2.2.2.2.checked.bp.le
  rw [div_eq_mul_inv] at heat ⊢
  nlinarith only [heat,tax,inv_pos.mpr hb,mul_nonneg vc wb]

lemma microClear (D:Design c j) (x:X D.δ D.N j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn)
    (k:Fin (epochs D.δ)) (i:Fin (pairs D.δ 16384)) (a:Fin (sweepLength j)) (side:Bool):
    let K:=epochs D.δ
    let P:=pairs D.δ 16384
    let J:=sweepLength j
    let t:=auxDate D.burn k i a side
    let m:=multiplierIndex D.N j
    let f:=score D.δ D.r j c D.N m D.burn x t
    let θ:=2/resolution D.N j
    θ≤f 0 ∧ (OneLinkVisits.atOld (K:=K) (P:=P) (J:=J) D.N D.burn t=none → θ≤f 1) ∧ θ≤f 2 ∧ θ≤f (if side then 4 else 3):=by
  intro K P J t m f θ
  let w:=physical D.δ D.r D.N j x
  let N:=D.N
  let b:=D.burn
  let L:=multiplier D.δ D.r D.N j c x
  let v:=slope D.N j x
  let Q:=resolution N j
  let m0:=lower D.δ P
  let gap:=2*(m0/8)
  let u:=code (K:=K) (P:=P) (J:=J) b t
  let e:=leftTick b k i
  let left:=coreDate J b k (.pair i true)
  let s:=OneLinkMotion.chart w k i a side
  have Z:=hardware D.hw x
  have W:=Z.2.2.2.2.2.2.2
  have hz:0<Q:=by have g:4≤Q:=Z.2.2.1;linarith
  have lp:0<L:=(room D.hw x).2.2.2.2.2.2.1
  have vp:0≤v:=(room D.hw x).2.2.1
  have bp:0<w.b:=W.checked.bp
  have jp:0<J:=(Nat.zero_le a.val).trans_lt a.isLt
  have pp:0<P:=(Nat.zero_le i.val).trans_lt i.isLt
  have ku:w.Kx<1:=by have g:w.Kx≤1/10:=W.checked.ku;linarith
  have launch:=OneLinkMotion.entrance x D.hw M (fun u h=>(D.live u h).1) D.term
  have trace:=OneLinkMotion.regular w N m b pp jp W.checked.kp ku launch k i
  have leftState:atTime w N m b left=OneLink.atInner w k i 0:=trace.2
  have microState:atTime w N m b t=s:=trace.1 a side
  have old:=OneLinkPhysical.microOld w N b (coreRun x D.hw M D.ni D.term D.live) W k i a side
  have vb:w.b=w.Kx*v:=(OneLinkMotion.launchData x D.hw).2.2.1
  have angle:=OneLink.microRise W vb k i a side
  have y:=OneLink.microCoordinates W k i a side
  have post:b+1≤t:=by dsimp [t,auxDate,OneLinkVisits.base,b];omega
  have fp:=pairedHelper D x t post old.1 (by change |(atTime w N m b t).p|≤_ ∧ |(atTime w N m b t).m|≤_;rw [microState];exact ⟨y.1,y.2.1⟩)
  have reads:=physicalViews (m:=m) (b:=b) x D.hw t
  have r0:=reads.1
  have r1:=reads.2.1
  have base:=(physicalViews (m:=m) (b:=b) x D.hw left).1
  erw [OneLinkPhysical.atRead w N m b t jp 0,microState] at r0
  erw [OneLinkPhysical.atRead w N m b t jp 1] at r1
  erw [OneLinkPhysical.atRead w N m b left jp 0,leftState] at base
  have addr:code (K:=K) (P:=P) (J:=J) b left=e:=OneLinkClock.compressed _ (OneLinkClock.strict P J (b+1) jp) _ _ (OneLinkVisits.leftBound b k i).le
  rw [addr] at base
  have le:=properSize D x hot M (.core k (.pair i true)) trivial
  change |score D.δ D.r j c N m b x left 0|≤1/Q at le
  have fb:=mul_le_mul_of_nonneg_left old.2.1 lp.le
  have fee:w.b^2*m0/8192≥64/Q:=Z.2.2.2.1
  have amt:w.b≤1:=by have h:w.Kx≤1/10:=W.checked.ku;have g:100*w.b≤w.Kx:=W.checked.bk;linarith
  have hiden:w.b*m0/8192≥w.b^2*m0/8192:=by
    have nn:0≤m0:=W.checked.positive.le
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left amt bp.le) nn]
  change 2/Q≤f 0 ∧ _
  have cmp: -v*avg (OneLink.atInner w k i 0)+w.b*(w.b*m0/8192)≤-v*avg s:=angle
  change f 0=L*oldRead w N b u 0-v*avg s at r0
  change score D.δ D.r j c N m b x left 0=L*oldRead w N b e 0-v*avg (OneLink.atInner w k i 0) at base
  change L*oldRead w N b e 0≤L*oldRead w N b u 0 at fb
  refine ⟨?_,?_,fp,?_⟩
  · simp only [div_eq_mul_inv] at fee ⊢
    have zn:=inv_pos.mpr hz
    simp only [one_div] at le
    nlinarith only [cmp,r0,base,(abs_le.mp le).1,fb,fee,zn]
  · intro no
    have d:=mul_le_mul_of_nonneg_left (old.2.2 no) lp.le
    have reserve:=originalRoom D x
    change 2/Q+10*v*w.b≤L*gap at reserve
    change f 1=L*oldRead w N b u 1 at r1
    change L*gap≤L*oldRead w N b u 1 at d
    change 2/Q≤f 1
    nlinarith only [reserve,r1,d,mul_nonneg vp bp.le]
  · have yn:=y.2.2
    have zn:=inv_pos.mpr hz
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at yn ⊢
    · change 2/Q≤f 3
      rw [show f 3=s.p from reads.2.2.2.1.trans (congrArg Scores.p microState)]
      change w.b*m0/8192/2≤s.p at yn
      simp only [div_eq_mul_inv] at fee ⊢;nlinarith only [yn,fee,hiden,zn]
    · change 2/Q≤f 4
      rw [show f 4=s.m from reads.2.2.2.2.trans (congrArg Scores.m microState)]
      change w.b*m0/8192/2≤s.m at yn
      simp only [div_eq_mul_inv] at fee ⊢;nlinarith only [yn,fee,hiden,zn]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
