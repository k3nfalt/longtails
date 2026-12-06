import LongTails.Proofs.SeparableLogisticOneLink.Replay

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open OneLinkClock (lift)
noncomputable section
variable {K P J:ℕ}
lemma leftPrior (N:ℤ)(burn:ℕ)(k:Fin K)(i:Fin P)(jp:0<J):
    let zero:Fin J:=⟨0,jp⟩
    let t:=auxDate burn k i zero true
    t+1=coreDate J burn k (.pair i true) ∧ atOld (K:=K) (P:=P) (J:=J) N burn t=none :=by
  intro zero t
  let f:=lift P J (burn+1)
  let u:=leftTick burn k i
  have eq:t=cell k i burn J+(2*J-1):=by dsimp [t,zero,auxDate,cell];omega
  have next:coreDate J burn k (.pair i true)=cell k i burn J+2*J:=(dates _ _ _).1
  refine ⟨by omega,?_⟩
  have prev:f (u-1)≤cell k i burn J:=by
    by_cases h:i.val+1<P
    · exact (prev_inside (J:=J) burn k i h).2.le
    · have e:=prev_first (J:=J) burn k i (by have :=i.isLt;omega)
      change f (u-1)+1=cell k i burn J at e
      omega
  exact old_gap N jp (leftBound burn k i) (by dsimp [u,leftTick,SeparableLogisticPivotClock.offset];omega)
    (by change f (u-1)<t;omega) (by rw [leftval];omega)
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open SeparableLogisticThreeSampleTime (epochs pairs noise)
open SeparableLogisticMixedPivots (lower)
variable {c j:ℝ}
noncomputable section
lemma latePair (D:Design c j) (x:X D.δ D.N j)
    (k:Fin (epochs D.δ))(i:Fin (pairs D.δ 16384))(rich:4≤(i.val:ℝ)*D.δ)
    (zero:Fin (sweepLength j)) (zi:zero.val=0):
    let w:=physical D.δ D.r D.N j x
    OneLink.weight w (.aux k (ExpandedClock.rank i true) zero true)≤21*w.b*D.δ ∧
      lower D.δ (pairs D.δ 16384)≤OneLink.weight w (.core k (.pair i true)) :=by
  intro w
  let δ:=D.δ
  let P:=pairs δ 16384
  let A:=epochs δ
  let Q:=resolution D.N j
  have z:=hardware D.hw x
  have W:=z.2.2.2.2.2.2.2
  have T:=W.checked
  have kp:0<w.Kx:=T.kp
  have ku:w.Kx≤1/10:=T.ku
  have ql:1/2≤w.q:=by change 1/2≤1-2*w.Kx;linarith only [ku]
  have qu:w.q≤1:=by change 1-2*w.Kx≤1;linarith only [kp]
  have qp:0<Q:=by have :=z.2.2.1;change 4≤Q at this;linarith only [this]
  have m0:lower δ P≤δ:=by
    have tiny:=D.hw.core.tiny
    have pos:=D.hw.core.pos
    change δ≤1/10^7 at tiny;change 0<δ at pos
    have sq:(1-δ)^2≤1:=by nlinarith only [mul_nonneg pos.le (show 0≤2-δ by linarith only [tiny])]
    have upper:=pow_le_one₀ (sq_nonneg (1-δ)) sq (n:=P)
    dsimp only [lower];nlinarith only [mul_le_mul_of_nonneg_right upper pos.le,pos]
  have bp:0<w.b:=T.bp
  have warm:1/Q≤w.b*δ/4:=by have heat:65536*(1/Q)≤w.b*lower δ P:=T.heat;linarith only [mul_le_mul_of_nonneg_left m0 bp.le,heat,one_div_pos.mpr qp]
  have plen:4≤(P:ℝ)*δ:=by
    have a:=(SeparableLogisticThreeSampleTime.depth D.hw.core.pos D.hw.core.tiny (show (16384:ℝ)≤16384 by norm_num)).2.2
    change 16384≤P*(1024*δ) at a;nlinarith only [a]
  have terminal:=OneLink.localTerminal (v:=w.a) (q:=w.q) D.hw.core D.hw.time w.gates T.fit T.tiny
    ql qu bp T.positive T.heat T.depth D.hw.core.pos warm plen (by linarith only [D.hw.core.tiny])
    (fun k i=>LaunchContraction.pair_small T k (ExpandedClock.rank i true)) k i.val i.isLt.le rich
  let o:=OneLink.after w (k.val*P+i.val)
  let a:=OneLink.packet w k i
  have top:o.p≤8*w.b*δ:=terminal.1
  have sm:a.dose≤13*δ:=LaunchContraction.pair_small T k (ExpandedClock.rank i true)
  have off:¬i.val=0:=by intro eq;rw [eq] at rich;norm_num at rich
  have rs:a.reset=none:=by simp [a,OneLink.packet,OneLink.blockAt,off]
  have idx:k.val*P+i.val<(epochs δ)*P:=by
    have s:=Nat.mul_le_mul_right P (show k.val+1≤epochs δ from k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at s;have hi:i.val<P:=i.isLt;omega
  have ok:=OneLink.ok D.hw.core D.hw.time w.gates T.fit T.tiny _ idx
  rw [OneLink.seq_at] at ok
  have rd:0≤a.left zero.val:=(ok.lo zero.val).1
  have old:=weightRange D.hw.core D.hw.time w.gates T.fit.core k (.pair i true)
  refine ⟨?_,old.1⟩
  change first (OneLink.atInner w k (ExpandedClock.rankRow (ExpandedClock.rank i true)) zero.val) _≤_
  simp only [ExpandedClock.rankRow_rank]
  change first (rewind w.q w.b a o zero.val) (a.left zero.val)≤_
  rw [zi] at rd ⊢
  simp only [rewind,walk,first,entered,rs,shift]
  nlinarith only [top,mul_le_mul_of_nonneg_left sm bp.le,rd]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open SeparableLogisticThreeSampleTime (epochs pairs)
open OneLinkMotion (multiplierIndex)
open OneLinkVisits (auxDate coreDate label)
noncomputable section
variable {c j B:ℝ}

lemma sharpArrival (D:Design c j) (x:X D.δ D.N j) (wide:(10:ℝ)^15≤j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn) (real:ℕ→Fin 5→ℝ)
    (z0:∀i,real 0 i=0)
    (step:∀t<OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j),∀i,
      real (t+1) i=real t i+∑a,Real.sigmoid (-(B*real t a))*matrix D.δ D.r D.N j c x a i)
    (k:Fin (epochs D.δ)) (i:Fin (pairs D.δ 16384)) (rich:4≤(i.val:ℝ)*D.δ):
    let J:=sweepLength j
    let v:=coreDate J D.burn k (.pair i true)
    let s:=v-1
    let w:=fun t a=>Real.sigmoid (-(B*real t a))
    let b:=(physical D.δ D.r D.N j x).b
    let G:=matrix D.δ D.r D.N j c x
    let Q:=resolution D.N j
    s+1=v ∧ w s 0≤1/2 ∧
      SeparableLogisticMixedPivots.lower D.δ (pairs D.δ 16384)≤w v 0 ∧
      w s 3≤21*b*D.δ ∧ (∀l:Fin 5,l≠3→w s l≤Real.exp (-(B/Q))) ∧
      (∑a:Fin 5,if a=0 then 0 else max (-(G a 0)) 0*w s a)≤21*b^2*D.δ+3*Real.exp (-(B/Q)):=by
  intro J v s w b G Q
  let m:=multiplierIndex D.N j
  let K:=epochs D.δ
  let P:=pairs D.δ 16384
  let z:=score D.δ D.r j c D.N m D.burn x
  have jp:0<j:=by linarith only [wide]
  have j0:0<J:=Nat.ceil_pos.mpr (by positivity)
  let ix:Fin J:=⟨0,j0⟩
  have next:=OneLinkVisits.leftPrior D.N D.burn k i j0
  change auxDate D.burn k i ix true+1=v ∧ OneLinkVisits.atOld (K:=K) (P:=P) (J:=J) D.N D.burn (auxDate D.burn k i ix true)=none at next
  have ts:s=auxDate D.burn k i ix true:=by dsimp only [s];omega
  have inc:s+1=v:=by omega
  have none:OneLinkVisits.atOld (K:=K) (P:=P) (J:=J) D.N D.burn s=none:=ts ▸ next.2
  have au:=OneLinkVisits.decodeAux D.burn k i ix true
  rw [←ts] at au
  have vp:v<OneLinkVisits.total D.burn K P J:=OneLinkVisits.address_bound (J:=J) D.burn (.core k (.pair i true))
  have sp:s<OneLinkVisits.total D.burn K P J:=by omega
  have np:0<(D.N:ℝ):=by linarith only [D.hw.size]
  have q4:4≤Q:=(hardware D.hw x).2.2.1
  have qp:0<Q:=by linarith
  have qb:Q≤B:=ThermalResolution.above (by linarith only [q4]) hot
  have bp:0<B:=qp.trans_le qb
  have control:=traceRows D x wide hot M real z0 step
  let h:=Pivot.aux k (ExpandedClock.rank i true) ix true
  have hidden:label D.N m D.burn s (3:Fin 5)=.gate h:=by simp [label,au,h]
  have noOther(l:Fin 5)(dl:l≠3):label (K:=K) (P:=P) (J:=J) D.N m D.burn s l=.sat false:=by
    fin_cases l <;> simp [label,none,au] at *
  have on:=OneLinkVisits.oldCore D.N j0 D.burn k (.pair i true)
  change OneLinkVisits.atOld (K:=K) (P:=P) (J:=J) D.N D.burn v=some (.pair k i true) at on
  have main:label (K:=K) (P:=P) (J:=J) D.N m D.burn v 0=.gate (.core k (.pair i true)):=by
    simp [label,on,SeparableLogisticPivotActions.read,Mark.ofCore]
  have kdot:G 3 0= -b:=by
    change _= -(slope D.N j x/j)
    simp [G,matrix,subentry,OneLinkGram.slow,OneLinkGram.tilt,physical]
    ring
  have hiddenWeight:=(control s sp 3).2.2.1 h hidden
  have mainWeight:=(control v vp 0).2.2.1 _ main
  have bound:=latePair D x k i rich ix rfl
  have hw:w s 3≤21*b*D.δ:=by change w s 3=OneLink.weight _ h at hiddenWeight;rw [hiddenWeight];exact bound.1
  have big:SeparableLogisticMixedPivots.lower D.δ P≤w v 0:=by change w v 0=OneLink.weight _ _ at mainWeight;rw [mainWeight];exact bound.2
  have cold(l:Fin 5)(d:l≠3):1/Q≤real s l:=by
    have sto:=allSigns D x wide hot M ⟨s,sp⟩ l false (noOther l d)
    change 2/Q≤z s l at sto
    have a:=abs_le.mp (control s sp l).1
    change -(1/Q)≤real s l-z s l ∧ _ at a
    rw [show 2/Q=2*(1/Q) by ring] at sto
    linarith only [sto,a.1]
  have other(l:Fin 5)(d:l≠3):w s l≤Real.exp (-(B/Q)):=by
    apply (LongTails.Proofs.SeparableLogisticFiring.sigmoid_neg_le_exp (B*real s l)).trans
    apply Real.exp_le_exp.mpr
    have r:=mul_le_mul_of_nonneg_left (cold l d) bp.le
    rw [mul_one_div] at r
    exact neg_le_neg r
  have self:w s 0≤1/2:=by
    apply Real.sigmoid_le_iff.mpr (neg_nonpos.mpr (mul_nonneg bp.le ((one_div_pos.mpr qp).le.trans (cold 0 (by decide))))) |>.trans
    rw [Real.sigmoid_zero,one_div]
  have bpos:0<b:=(hardware D.hw x).2.2.2.2.2.2.2.checked.bp
  have unit(l:Fin 5)(d:l≠3):max (-(G l 0)) 0*w s l≤Real.exp (-(B/Q)):=by
    have bd:=abs_le.mp (matrix_unit D.hw x l 0)
    have u:max (-(G l 0)) 0≤1:=max_le (by change -(_ : ℝ)≤_;linarith only [bd.1]) (by norm_num)
    exact (mul_le_mul_of_nonneg_right u (Real.sigmoid_nonneg _)).trans (by simpa only [one_mul] using other l d)
  refine ⟨inc,self,big,hw,other,?_⟩
  simp only [Fin.sum_univ_succ,Fin.isValue,ite_true,
    Fin.succ_zero_eq_one,Fin.reduceSucc,Fin.reduceEq,ite_false,zero_add]
  change _+( _+(max (-(G 3 0)) 0*w s 3+_))≤_
  rw [kdot,neg_neg,max_eq_left bpos.le]
  nlinarith only [unit 1 (by decide),unit 2 (by decide),unit 4 (by decide),mul_le_mul_of_nonneg_left hw bpos.le]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
