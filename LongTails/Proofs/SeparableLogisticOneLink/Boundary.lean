import LongTails.Proofs.SeparableLogisticOneLink.Inactive

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLink
open SeparableLogisticMixedPivots (lower)
variable {K P J:ℕ} {w:Model K P J} {τ t:ℝ}
noncomputable section
lemma entryBounds' (W:Window w τ t) (k:Fin K) (i:Fin P):
    let z:=atInner w k i 0
    let h:=w.b*lower w.δ P
    h≤z.p ∧ h≤z.m ∧ |z.p|≤10*w.b ∧ |z.m|≤10*w.b:=by
  intro z h
  let n:=k.val*P+i.val
  have hi:n<K*P:=by
    have le:=Nat.mul_le_mul_right P (show k.val+1≤K from k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at le;dsimp only [n];have ix:=i.isLt;omega
  let a:=packet w k i
  let y:=entered w.b a (after w n)
  let win:=W.checked
  have good:BlockOK (lower w.δ P) t a:=by
    have q:=ok (S:=win.scale) (T:=win.time) w.gates win.fit win.tiny n hi
    simpa [a,n,seq_at,packet,regular] using q
  have bp:0<w.b:=win.bp
  have heat:65536*t≤w.b*lower w.δ P:=win.heat
  have get:=entryBounds bp win.positive heat good ((windowCharts W).1 n hi.le)
  change 0≤y.p ∧ 0≤y.m ∧ y.p+y.m≤3*w.b at get
  have ep:z.p=y.p+w.b*a.dose:=rfl
  have em:z.m=y.m+w.b*a.dose:=rfl
  have low:=mul_le_mul_of_nonneg_left good.tlo bp.le
  have up:=mul_le_mul_of_nonneg_left good.thi bp.le
  have nn:0≤h:=mul_nonneg bp.le win.positive.le
  change h≤w.b*a.dose at low
  rw [ep,em,abs_of_nonneg (by linarith only [get.1,low,nn]),abs_of_nonneg (by linarith only [get.2.1,low,nn])]
  refine ⟨by linarith only [get.1,low],by linarith only [get.2.1,low],?_,?_⟩ <;> linarith only [up,get.1,get.2.1,get.2.2,bp]

lemma tails (W:Window w τ t) (k:Fin K):
    let z:=shift (w.b*w.coreWeight k .initial) (w.gates.mid k)
    let o:=shift w.b (after w (k.val*P))
    let h:=w.b*lower w.δ P-t
    h≤z.p ∧ h≤z.m ∧ |z.p|≤10*w.b ∧ |z.m|≤10*w.b ∧
      w.b≤o.p ∧ w.b≤o.m ∧ |o.p|≤10*w.b ∧ |o.m|≤10*w.b:=by
  intro z o h
  have win:=W.checked
  have mid:=win.fit.mid k
  change |(w.gates.mid k).p|≤t ∧ |(w.gates.mid k).m|≤t at mid
  have hp:=abs_le.mp mid.1;have hm:=abs_le.mp mid.2
  have lim:=weightRange win.scale win.time w.gates win.fit.core k .initial
  change lower w.δ P≤w.coreWeight k .initial ∧ w.coreWeight k .initial≤5/8 at lim
  have bp:0<w.b:=win.bp
  have lo:=mul_le_mul_of_nonneg_left lim.1 bp.le
  have up:=mul_le_mul_of_nonneg_left lim.2 bp.le
  have tn:0≤t:=win.tiny
  have heat:65536*t≤w.b*lower w.δ P:=win.heat
  have good:= (windowCharts W).1 (k.val*P) (Nat.mul_le_mul_right P k.isLt.le)
  change 0≤(after w (k.val*P)).p ∧ 0≤(after w (k.val*P)).m ∧ (after w (k.val*P)).p+(after w (k.val*P)).m≤w.b/64 at good
  dsimp only [h,z,o,shift]
  rw [abs_of_nonneg (by linarith only [hp.1,lo,heat,tn]),abs_of_nonneg (by linarith only [hm.1,lo,heat,tn]),abs_of_nonneg (add_nonneg good.1 bp.le),abs_of_nonneg (add_nonneg good.2.1 bp.le)]
  exact ⟨by linarith only [hp.1,lo],by linarith only [hm.1,lo],by linarith only [hp.2,up,lo,heat,bp],by linarith only [hm.2,up,lo,heat,bp],by linarith only [good.1],by linarith only [good.2.1],by linarith only [good.1,good.2.1,good.2.2,bp],by linarith only [good.1,good.2.1,good.2.2,bp]⟩
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLink

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical
open OneLinkVisits (coreDate)
open OneLinkMotion (lastTime)
open SeparableLogisticPivotClock (location slot offset length)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticNominalScores (matrix)
open SeparableLogisticMixedPivots (Gate)
variable {K P J:ℕ}
noncomputable section
lemma lastRight (b:ℕ) (k:Fin K) (pp:0<P):
    coreDate J b k (.pair (⟨0,pp⟩:Fin P) false)=lastTime (P:=P) (J:=J) b k 0:=by
  rw [(OneLinkVisits.dates ..).2]
  change OneLinkVisits.base (P:=P) b J k+(P-1-0)*OneLinkClock.stride J+OneLinkClock.stride J=OneLinkVisits.base (P:=P) b J k+(P*OneLinkClock.stride J+0)
  rw [Nat.sub_zero,Nat.add_zero]
  have e:(P-1)*OneLinkClock.stride J+OneLinkClock.stride J=P*OneLinkClock.stride J:=by rw [←Nat.succ_mul,show (P-1).succ=P by omega]
  omega
lemma codeTail (b:ℕ) (k:Fin K) (d:Fin 4) (pp:0<P) (jp:0<J):
    code (K:=K) (P:=P) (J:=J) b (lastTime (P:=P) (J:=J) b k d)=offset b P k+(2*P-1+d.val):=by
  let u:=offset b P k+(2*P-1+d.val)
  have lt:2*P-1+d.val<SeparableLogisticPivotClock.width P:=by dsimp [SeparableLogisticPivotClock.width];omega
  have h:=SeparableLogisticPivotClock.offset_lt (b:=b) k lt
  have e:OneLinkClock.lift P J (b+1) u=lastTime (P:=P) (J:=J) b k d:=by
    change OneLinkClock.lift P J ((b+1)+((0:ℕ))) ((b+1+(K-1-k.val)*OneLinkClock.former P)+(2*P-1+d.val))=_
    rw [Nat.add_zero,OneLinkClock.dense P J _ _ _ lt]
    change OneLinkVisits.base (P:=P) b J k+OneLinkClock.slot P J (2*P-1+d.val)=_
    dsimp only [lastTime]
    by_cases dz:d.val=0
    · simp only [dz,Nat.add_zero]
      rw [OneLinkClock.slot,ite_eq_left (by omega),ite_eq_right (by omega),Nat.sub_zero,OneLinkClock.boundary,show (2*P-1)/2+1=P by omega]
    · rw [show 2*P-1+d.val=2*P+(d.val-1) by omega,OneLinkClock.tail];omega
  rw [←e];exact OneLinkClock.compressed _ (OneLinkClock.strict P J (b+1) jp) _ u h.le

lemma tailBounds (w:Model K P J) (N:ℤ) (b:ℕ) (jp:0<J) (pp:0<P) {lo gap τ t:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (R:SeparableLogisticGuardedRun.Run w.gates.source w.δ w.r w.a lo gap (stream N b) 0 (length b K P) ⟨0,0,0⟩ out)
    (W:OneLink.Window w τ t) (k:Fin K):
    let e:=offset b P k
    (∀l:Fin 2,oldRead w N b (e+(2*P-1)) (l.castLE (by decide))≤14*w.δ) ∧
    (∀l:Fin 2,oldRead w N b (e+2*P) (l.castLE (by decide))≤14*w.δ) ∧
      2/5≤oldRead w N b (e+(2*P+2)) 2:=by
  intro e
  let i:Fin P:=⟨0,pp⟩
  let g:Gate P:=.pair i false
  let W0:=W.checked
  have h:=pairSmall w N b jp R W k i
  have r0:OneLinkVisits.leftTick b k i+1=e+(2*P-1):=by dsimp [OneLinkVisits.leftTick,e,i];omega
  dsimp only at h
  rw [r0] at h
  have s:=(oldPivot w N b jp R k .initial)
  have f:=(oldPivot w N b jp R k .third)
  have p:=pairStep w N b k i false 1
  dsimp only at p
  have q:(slot b (k,g)).1.val=e+(2*P-1):=by dsimp [slot,location,i,g,e];omega
  change oldRead w N b ((slot b (k,g)).1.val+1) 1=oldRead w N b (slot b (k,g)).1.val 1+w.coreWeight k g*1 at p
  rw [q,show e+(2*P-1)+1=e+2*P by omega,mul_one] at p
  have sy:=oldPivot w N b jp R k g
  change oldRead w N b (slot b (k,g)).1.val 1=(w.gates.source.inputs k).pair₂ i at sy
  rw [q] at sy
  have y:=W0.fit.core.2.2.2 k
  change (w.gates.source.inputs k).small τ at y
  have apos:0<w.δ:=W0.scale.pos
  have slim:τ≤w.δ/2^20:=W0.time.small
  have d:w.coreWeight k g≤13*w.δ:=by
    have v:=LaunchContraction.pair_small W0 k (ExpandedClock.rank i false)
    simpa [g,OneLink.regular,Model.block,blockAt,Model.coreWeight,ExpandedClock.rankRow_rank,ExpandedClock.rankFirst_rank] using v
  change oldRead w N b (e+2*P) 0=(w.gates.source.inputs k).pivot₁ at s
  change oldRead w N b (e+(2*P+1)) 2=(w.gates.source.inputs k).pivot₃ at f
  refine ⟨h.2,?_,?_⟩
  · intro l;fin_cases l
    · change oldRead w N b (e+2*P) 0≤_;linarith only [s,(abs_le.mp y.2.1).2,slim,apos]
    · change oldRead w N b (e+2*P) 1≤_;linarith only [p,sy,(abs_le.mp (y.2.2.1 i)).2,d,slim,apos]
  · have g3:stream N b (e+(2*P+1))=SeparableLogisticPivotActions.read N (.third k : SeparableLogisticPivotClock.Tick K P):=by
      dsimp only [e];rw [SeparableLogisticClockAddress.at_block N k (2*P+1) (by dsimp [SeparableLogisticPivotClock.width];omega),SeparableLogisticPivotClock.third_at]
    have en:=nextRead w N b (e+(2*P+1)) 2
    simp only [source,g3,Fin.sum_univ_succ,SeparableLogisticPivotActions.read] at en
    let F:=SeparableLogisticShiftedScale.frame w.δ w.r w.gates.source.β w.gates.source.κ
    change oldRead w N b ((e+(2*P+1))+1) 2=oldRead w N b (e+(2*P+1)) 2+(0*(-F.b)+(1*F.d+(w.coreWeight k .third*F.z+0))) at en
    have ed:((e+(2*P+1))+1)=e+(2*P+2):=by omega
    rw [ed] at en
    have C:SeparableLogisticMixedGates.Box F w.δ:=(W0.scale.bounds W0.fit.core.1 W0.fit.core.2.1).1
    have wp:0≤w.coreWeight k .third:=W0.positive.le.trans (weightRange W0.scale W0.time w.gates W0.fit.core k .third).1
    have fn:=mul_nonneg wp ((show 0≤F.z by linarith only [C.diag.1]))
    linarith only [en,f,(abs_le.mp y.1).1,C.first.1,C.gap.2,fn,slim,C.tiny]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkPhysical

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open SeparableLogisticPivotClock (Tick length slot tick)
open SeparableLogisticClockAddress (stream)
open OneLinkClock (lift)
open OneLinkPhysical (code)
noncomputable section
variable {K P J:ℕ}
lemma aligned {N:ℤ} {b t:ℕ} {o:Tick K P} (on:atOld (J:=J) N b t=some o):
    let u:=code (K:=K) (P:=P) (J:=J) b t
    ∃h:u<length b K P,lift P J (b+1) u=t ∧ tick N b ⟨u,h⟩=o:=by
  unfold atOld at on
  dsimp only at on ⊢
  split at on
  · rename_i h;exact ⟨h.1,h.2,Option.some.inj on⟩
  · contradiction
lemma atStream {N:ℤ} {b t:ℕ} {o:Tick K P} (on:atOld (J:=J) N b t=some o):
    stream N b (code (K:=K) (P:=P) (J:=J) b t)=SeparableLogisticPivotActions.read N o:=by
  obtain ⟨lt,_,eq⟩:=aligned on
  simp only [stream,dite_eq_left lt,SeparableLogisticPivotActions.word,eq]
lemma oldPivotAddr {N:ℤ} {b t:ℕ} {o:Tick K P} (on:atOld (J:=J) N b t=some o)
    {l:Fin 3} {k a} (proper:SeparableLogisticPivotActions.read N o l=.pivot k a):
    address (J:=J) b (.core k a)=(t,l.castLE (by decide)):=by
  obtain ⟨lt,date,_⟩:=aligned on
  let u:Fin (length b K P):=⟨_,lt⟩
  have g:stream N b u l=.pivot k a:=by rw [←proper];exact congrFun (atStream on) l
  have addr:=(SeparableLogisticClockAddress.named N u l).2 k a g
  have row: (SeparableLogisticPivotClock.location a).2=l:=congrArg Prod.snd addr
  have time: (slot b (k,a)).1.val=u.val:=congrArg (fun t=>t.1.val) addr
  simp only [address,coreDate,time,row];exact Prod.ext date rfl
lemma oldHalf {N:ℤ} {b t:ℕ} {o:Tick K P} (on:atOld (J:=J) N b t=some o)
    {l:Fin 3} (half:SeparableLogisticPivotActions.read N o l=.half):t=0:=by
  obtain ⟨lt,date,_⟩:=aligned on
  let u:Fin (length b K P):=⟨_,lt⟩
  have eq:stream (K:=K) (P:=P) N b u l=.half:=by rw [←half];exact congrFun (atStream on) l
  have zero:=(SeparableLogisticClockAddress.named N u l).1 eq
  change lift P J (b+1) u.val=t at date;rw [zero] at date
  simpa [lift] using date.symm
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex atTime)
open OneLinkVisits (atOld)
open SeparableLogisticPivotClock (Tick)
open SeparableLogisticThreeSampleTime (epochs pairs)
variable {c j B:ℝ}
noncomputable section
lemma sat01 (D:Design c j) (x:X D.δ D.N j) (M:Matches x D.r c B (multiplierIndex D.N j) D.burn)
    (t:ℕ) (l:Fin 2) (hot:Bool) (o:Tick (epochs D.δ) (pairs D.δ 16384))
    (on:atOld (J:=sweepLength j) D.N D.burn t=some o)
    (act:SeparableLogisticPivotActions.read D.N o (l.castLE (by decide))=.saturated hot)
    (bound:let w:=physical D.δ D.r D.N j x
       let s:=atTime w D.N (multiplierIndex D.N j) D.burn t
       |avg s|≤10*w.b):
    let z:=score D.δ D.r j c D.N (multiplierIndex D.N j) D.burn x t (l.castLE (by decide))
    let θ:=2/resolution D.N j
    if hot then z≤ -θ else θ≤z:=by
  intro z θ
  let w:=physical D.δ D.r D.N j x
  let n:=OneLinkPhysical.coefficients w D.N (multiplierIndex D.N j) D.burn t
  let old:=FiveGram.coreReads (Shooting.projected D.δ D.r x) n
  let gap:=2*(SeparableLogisticMixedPivots.lower D.δ (pairs D.δ 16384)/8)
  let v:=slope D.N j x
  let s:=atTime w D.N (multiplierIndex D.N j) D.burn t
  let L:=multiplier D.δ D.r D.N j c x
  have sl:0<j:=by linarith only [D.hw.sweep]
  have jp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity)
  obtain ⟨lt,_,_⟩:=OneLinkVisits.aligned on
  have p:=OneLinkPhysical.prefixGuard (m:=multiplierIndex D.N j) w jp (coreRun x D.hw M D.ni D.term D.live) lt (l.castLE (by decide))
  rw [OneLinkVisits.atStream on,act] at p
  have obs:=physicalViews (m:=multiplierIndex D.N j) (b:=D.burn) x D.hw t
  have lp:0≤L:=(room D.hw x).2.2.2.2.2.2.1.le
  have vp:0≤v:=(room D.hw x).2.2.1
  have bp:0≤w.b:=(hardware D.hw x).2.2.2.2.2.2.2.checked.bp.le
  have debt:θ+10*v*w.b≤L*gap:=originalRoom D x
  have corr:|v*avg s|≤v*(10*w.b):=by rw [abs_mul,abs_of_nonneg vp];exact mul_le_mul_of_nonneg_left bound vp
  have corr0:=abs_le.mp corr
  have δv:=mul_nonneg vp bp
  fin_cases l <;> cases hot <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · change gap≤old 0 at p
    have eq:z=L*old 0-v*avg s:=obs.1
    nlinarith only [mul_le_mul_of_nonneg_left p lp,debt,corr0.2,eq]
  · change old 0≤ -gap at p
    have eq:z=L*old 0-v*avg s:=obs.1
    nlinarith only [mul_le_mul_of_nonneg_left p lp,debt,corr0.1,eq]
  · change gap≤old 1 at p
    have eq:z=L*old 1:=obs.2.1
    nlinarith only [mul_le_mul_of_nonneg_left p lp,debt,δv,eq]
  · change old 1≤ -gap at p
    have eq:z=L*old 1:=obs.2.1
    nlinarith only [mul_le_mul_of_nonneg_left p lp,debt,δv,eq]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex atTime lastTime)
open OneLinkVisits (coreDate)
open OneLinkPhysical (oldRead code)
open SeparableLogisticThreeSampleTime (epochs pairs)
open SeparableLogisticMixedPivots (lower)
variable {c j B:ℝ}
noncomputable section
def hiddenAt (D:Design c j) (x:X D.δ D.N j) (t:ℕ):=
  atTime (physical D.δ D.r D.N j x) D.N (multiplierIndex D.N j) D.burn t
lemma mainClear (D:Design c j) (x:X D.δ D.N j)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn) (k:Fin (epochs D.δ)) (t:ℕ)
    (place:(∃i:Fin (pairs D.δ 16384),t=coreDate (sweepLength j) D.burn k (.pair i true)) ∨
       ∃d:Fin 4,t=lastTime (P:=pairs D.δ 16384) (J:=sweepLength j) D.burn k d):
    let w:=physical D.δ D.r D.N j x
    let Q:=resolution D.N j
    let m:=multiplierIndex D.N j
    let z:=hiddenAt D x t
    |avg z|≤10*w.b ∧ (t≠coreDate (sweepLength j) D.burn k (.third:SeparableLogisticMixedPivots.Gate (pairs D.δ 16384)) →
      2/Q≤z.p ∧ 2/Q≤z.m ∧ 2/Q≤score D.δ D.r j c D.N m D.burn x t 2):=by
  intro w Q m z
  let K:=epochs D.δ
  let P:=pairs D.δ 16384
  let J:=sweepLength j
  let b:=D.burn
  let m0:=lower D.δ P
  have W:=(hardware D.hw x).2.2.2.2.2.2.2
  have win:=W.checked
  have jp0:0<j:=by linarith only [D.hw.sweep]
  have jp:0<J:=Nat.ceil_pos.mpr (by positivity)
  have pp:0<P:=Nat.ceil_pos.mpr (by positivity [D.hw.core.pos])
  have ku:w.Kx<1:=by have g:w.Kx≤1/10:=win.ku;linarith
  have bounds:=hardware D.hw x
  have qp:0<Q:=by have g:4≤Q:=bounds.2.2.1;linarith
  have hp:65536*(1/Q)≤w.b*m0:=win.heat
  have H:2/Q≤w.b*m0-1/Q:=by have :=inv_pos.mpr qp;simp only [div_eq_mul_inv,one_mul] at hp ⊢;linarith
  have massrange:=weightRange D.hw.core D.hw.time w.gates win.fit.core k .initial
  have mb:m0≤1:=massrange.1.trans (massrange.2.trans (by norm_num))
  have bp:0<w.b:=win.bp
  have hb:2/Q≤w.b:=by linarith only [H,mul_le_mul_of_nonneg_left mb bp.le,one_div_pos.mpr qp]
  have launch:=OneLinkMotion.entrance x D.hw M (fun u h=>(D.live u h).1) D.term
  have run:=coreRun x D.hw M D.ni D.term D.live
  have ppair:=OneLinkPhysical.pairSmall w D.N b jp run W k
  have ptail:=OneLinkPhysical.tailBounds w D.N b jp pp run W k
  have move {d:ℕ} (h:t=d):z=atTime w D.N m b d:=congrArg (hiddenAt D x) h
  rcases place with ⟨i,place⟩|⟨d,place⟩
  · have eq:z=OneLink.atInner w k i 0:=(move place).trans (OneLinkMotion.regular w D.N m b pp jp win.kp ku launch k i).2
    obtain ⟨p,n,y,y'⟩:=OneLink.entryBounds' W k i
    rw [←eq] at p n y y'
    change w.b*m0≤z.p at p;change w.b*m0≤z.m at n
    have cut:=OneLinkClock.compressed _ (OneLinkClock.strict P J (b+1) jp) _ _ (OneLinkVisits.leftBound b k i).le
    have code':code (K:=K) (P:=P) (J:=J) b t=OneLinkVisits.leftTick b k i:=by rw [place];exact cut
    have tb:b+1≤t:=by rw [place,(OneLinkVisits.dates ..).1];dsimp [OneLinkVisits.cell,OneLinkVisits.base,b];omega
    have safe:=pairedHelper D x t tb (by dsimp only;rw [code'];exact (ppair i).1) ⟨y,y'⟩
    exact ⟨(avg_skew y y').1,fun _=>⟨by linarith only [H,p,one_div_pos.mpr qp],by linarith only [H,n,one_div_pos.mpr qp],safe⟩⟩
  · have tr:=OneLinkMotion.visits_tail w D.N m b k pp jp win.kp ku (OneLinkMotion.epoch w D.N m b pp jp win.kp ku launch _ (by omega))
    let y:=shift (w.b*w.coreWeight k .initial) (w.gates.mid k)
    let o:=shift w.b (OneLink.after w (k.val*P))
    let e:=SeparableLogisticPivotClock.offset b P k
    have cc:=OneLinkPhysical.codeTail b k d pp jp
    have ct:code (K:=K) (P:=P) (J:=J) b t=e+(2*P-1+d.val):=by rw [place];exact cc
    have tb:b+1≤t:=by rw [place];dsimp [lastTime,OneLinkVisits.base,b];omega
    have tsm:=OneLink.tails W k
    change _≤y.p ∧ _≤y.m ∧ |y.p|≤10*w.b ∧ |y.m|≤10*w.b ∧ _≤o.p ∧ _≤o.m ∧ |o.p|≤10*w.b ∧ |o.m|≤10*w.b at tsm
    obtain ⟨yp,ym,ya,yb,op,om,oa,ob⟩:=tsm
    have a0 (eq:z=y) (sm:∀l:Fin 2,oldRead w D.N b (code (K:=K) (P:=P) (J:=J) b t) (l.castLE (by decide))≤14*D.δ):
        |avg z|≤10*w.b ∧ 2/Q≤z.p ∧ 2/Q≤z.m ∧ 2/Q≤score D.δ D.r j c D.N m b x t 2:=by
      obtain ⟨ya',yb'⟩:|z.p|≤10*w.b ∧ |z.m|≤10*w.b:=eq ▸ ⟨ya,yb⟩
      exact ⟨(avg_skew ya' yb').1,eq ▸ H.trans yp,eq ▸ H.trans ym,pairedHelper D x t tb sm ⟨ya',yb'⟩⟩
    fin_cases d
    · have h:=a0 ((move place).trans tr.1) (by rw [ct];change ∀l:Fin 2,oldRead w D.N b (e+(2*P-1)) _≤_;exact ptail.1)
      exact ⟨h.1,fun _=>h.2⟩
    · have q:e+(2*P-1+1)=e+2*P:=by omega
      have h:=a0 ((move place).trans tr.2.1) (by rw [ct];change ∀l:Fin 2,oldRead w D.N b (e+(2*P-1+1)) _≤_;rw [q];exact ptail.2.1)
      exact ⟨h.1,fun _=>h.2⟩
    · have eq:z=w.gates.mid k:=(move place).trans tr.2.2.1
      have mid:=win.fit.mid k
      have small:1/Q≤10*w.b:=by have zn:=inv_pos.mpr qp;simp only [div_eq_mul_inv,one_mul] at hb ⊢;linarith only [hb,zn,bp]
      have ya':|(w.gates.mid k).p|≤1/Q:=mid.1
      have yb':|(w.gates.mid k).m|≤1/Q:=mid.2
      refine ⟨eq ▸ (avg_skew (ya'.trans small) (yb'.trans small)).1,?_⟩
      intro neq
      exact (neq (place.trans (OneLinkMotion.tailDates (P:=P) (J:=J) b k).2.symm)).elim
    · have eq:z=o:=(move place).trans tr.2.2.2.1
      have qa:|z.p|≤10*w.b:=eq ▸ oa
      have qb:|z.m|≤10*w.b:=eq ▸ ob
      have old:=OneLinkPhysical.atRead w D.N m b t jp (2:Fin 3)
      have cce:code (K:=K) (P:=P) (J:=J) b t=e+(2*P+2):=by rw [ct];change _+(2*P-1+3)=_;omega
      rw [cce] at old
      have sz:=safeHelper D x t (old.symm ▸ ptail.2.2) ⟨qa,qb⟩
      exact ⟨(avg_skew qa qb).1,fun _=>⟨eq ▸ hb.trans op,eq ▸ hb.trans om,sz⟩⟩
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
