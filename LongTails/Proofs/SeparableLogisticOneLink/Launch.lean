import LongTails.Proofs.SeparableLogisticOneLink.Proper

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open SeparableLogisticThreeSampleTime (epochs pairs noise)
open SeparableLogisticMixedPivots (lower)
variable {c j B:ℝ}
noncomputable section
lemma launchCap (D:Design c j) (x:X D.δ D.N j)
    (M:Matches x D.r c B (OneLinkMotion.multiplierIndex D.N j) D.burn):
    let w:=physical D.δ D.r D.N j x
    let m:=OneLinkMotion.multiplierIndex D.N j
    512*(m:ℝ)*max (w.b*Shooting.launch x true) (w.b*Shooting.launch x false)≤w.b:=by
  intro w m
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
  have ap:0<A:=by
    by_contra! z;have zero:A=0:=by omega
    have l:=(SeparableLogisticThreeSampleTime.rounds D.hw.core.pos D.hw.core.tiny).1;change 1/2^21≤(A:ℝ)*δ at l;rw [zero] at l;norm_num at l
  let k:Fin A:=⟨A-1,by omega⟩
  have end':k.val+1=A:=by dsimp [k];omega
  have h:=OneLink.terminal (v:=w.a) (q:=w.q) D.hw.core D.hw.time w.gates T.fit T.tiny ql qu bp T.positive T.heat T.depth
    D.hw.core.pos warm plen (by linarith only [D.hw.core.tiny]) (fun k i=>LaunchContraction.pair_small T k (ExpandedClock.rank i true)) k
  have enter:=start_hidden D.hw M
  change (OneLink.after w ((k.val+1)*P)).p≤8*w.b*δ ∧ (OneLink.after w ((k.val+1)*P)).m≤4*w.b*δ at h
  rw [end',enter.1,enter.2] at h
  have mr:0≤(m:ℝ):=by exact_mod_cast (OneLinkMotion.launchData x D.hw).1.le
  have cap:512*(m:ℝ)*8*δ≤1:=by simpa only [m,OneLinkMotion.multiplierIndex,Int.cast_natCast] using z.2.2.2.2.2.2.1
  have da:0<δ:=D.hw.core.pos
  have maximum:max (w.b*Shooting.launch x true) (w.b*Shooting.launch x false)≤8*w.b*δ:=max_le h.1 (by nlinarith only [h.2,mul_nonneg bp.le da.le])
  nlinarith only [mul_le_mul_of_nonneg_left maximum (show 0≤512*(m:ℝ) by positivity),mul_le_mul_of_nonneg_right cap bp.le]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex)
open SeparableLogisticMixedBurn (State Good terminal)
open Startup (integerState tight)
open OneLinkBurn (tracked period residue phase counter)
variable {c j B:ℝ}
noncomputable section

lemma burnInts {N m e:ℤ} {x:State} (big:100≤N) (good:Good N x) (mp:0<m) (room:100*m<period N)
    (tr:tracked (period N) m (residue N m e x) x.t):
    |residue N m e x|≤period N ∧ |e|≤3*m:=by
  have res:|residue N m e x|≤period N:=by
    dsimp only [tracked] at tr
    split at tr <;> rw [abs_le] <;> omega
  have ph:-(2*period N)≤phase x ∧ phase x≤2*period N:=by
    rcases good with ⟨t,l,u,v,v',_⟩;dsimp only [period,phase];rcases t with t|t|t <;> omega
  have pos:0<period N:=by omega
  have left:=mul_le_mul_of_nonneg_left ph.1 mp.le
  have right:=mul_le_mul_of_nonneg_left ph.2 mp.le
  have piece:=abs_le.mp res
  dsimp only [residue] at piece
  refine ⟨res,abs_le.mpr ⟨?_,?_⟩⟩
  · apply (Int.mul_le_mul_right pos).mp
    nlinarith only [piece.1,right,mul_nonneg (show 0≤m-1 by omega) pos.le]
  · apply (Int.mul_le_mul_right pos).mp
    nlinarith only [piece.2,left,mul_nonneg (show 0≤m-1 by omega) pos.le]

lemma burnSignal (D:Design c j) (x:X D.δ D.N j):
    let w:=physical D.δ D.r D.N j x
    let m:=multiplierIndex D.N j
    16/resolution D.N j≤w.b/(32*(m:ℝ)):=by
  intro w m
  let v:=slope D.N j x
  let y:=Shooting.launch x true
  let z:=Shooting.launch x false
  have H:=D.hw
  have jp:0<j:=by linarith only [H.sweep]
  have np:0<(D.N:ℝ):=by linarith only [H.size]
  have bounds:=OneLinkMotion.launchData x H
  have mp:0<(m:ℝ):=by exact_mod_cast bounds.1
  have res:=OneLinkScale.resources H.size jp H.fit H.raw (Shooting.launch_range x true) (Shooting.launch_range x false)
  have ar:32*(m:ℝ)/(47*(D.N:ℝ)-8+8*(y+z))=v:=by exact_mod_cast res.2.2.1
  have yp:=Shooting.launch_range x true
  have zp:=Shooting.launch_range x false
  have den:0<47*(D.N:ℝ)-8+8*(y+z):=by linarith only [H.size,yp.1,zp.1]
  have top:47*(D.N:ℝ)-8+8*(y+z)≤64*D.N:=by linarith only [H.size,yp.2,zp.2]
  have val:32*(m:ℝ)=v*(47*(D.N:ℝ)-8+8*(y+z)):=(div_eq_iff den.ne').mp ar
  have vp:0<v:=res.1
  have r:32*(m:ℝ)≤v*(64*D.N):=val.trans_le (mul_le_mul_of_nonneg_left top vp.le)
  have eq:w.b*j=v:=div_mul_cancel₀ _ jp.ne'
  have nn:(1:ℝ)≤D.N:=by linarith only [H.size]
  have pos:0<resolution D.N j:=by dsimp [resolution];positivity
  rw [div_le_div_iff₀ pos (by positivity)]
  dsimp only [resolution]
  have u:(m:ℝ)≤2*v*(D.N:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_right r np.le,mul_le_mul_of_nonneg_left nn mp.le]
  rw [←eq] at u
  nlinarith only [u,mp]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex mean fast atTime)
open Startup (integerState)
open OneLinkBurn (counter Y)
variable {c j:ℝ}
noncomputable section

lemma burnValues (D:Design c j) (x:X D.δ D.N j) (i:ℕ) (ii:i≤D.burn):
    let N:=D.N
    let m:=multiplierIndex N j
    let A:=integerState N i
    let e:=counter N m i
    let w:=physical D.δ D.r N j x
    let v:=slope N j x
    let u:=-2+17*v/8
    let y:=w.b*Shooting.launch x true
    let z:=w.b*Shooting.launch x false
    let Y₀:=OneLinkBurn.Y N m e w.b y z A
    let F₀:=(y-z)/2*((A.v:ℝ)/N)
    let f:=Shooting.projected D.δ D.r x
    let p:=SeparableLogisticMixedBurnScores.pos f A
    let L:=multiplier D.δ D.r N j c x
    let obs:=score D.δ D.r j c N m D.burn x (i+1)
    obs 0=L*p.x-v*Y₀ ∧ obs 1=L*f.score₂ p ∧
    obs 2=L*f.score₃ p+u*Y₀+w.h/(1-w.Kx)*F₀ ∧
    obs 3=OneLinkBurn.read N m e w.b y z A ∧ obs 4=OneLinkBurn.read N m e w.b z y A:=by
  intro N m A e w v u y z Y₀ F₀ f p L obs
  let W:=FiveGram.burnWeights A e
  have bounds:=OneLinkMotion.launchData x D.hw
  have m0:=(OneLinkBurn.mean_eq (K:=w.Kx) bounds.1 A (e:=e) bounds.2.2.2.2.2)
  have ym:mean w.Kx v u W=Y₀:=by
    change w.Kx*(W 3+W 4-v*W 0+u*W 2)=_
    change (-w.b)*W 0+(-2*w.Kx+17*w.b/8)*W 2+w.Kx*(W 3+W 4)=Y₀ at m0
    rw [←m0,←bounds.2.2.2.2.1,bounds.2.2.1,bounds.2.2.2.1];ring
  have fm:fast w.Kx w.h W=F₀:=by
    rw [show fast w.Kx w.h W=w.h*(A.v:ℝ)/2 from FiveGram.burnFast A e w.Kx w.h]
    change ((w.b*(Shooting.launch x true-Shooting.launch x false))/(N:ℝ))*(A.v:ℝ)/2=_
    dsimp only [F₀,y,z];ring
  have jp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity [show 0<j by linarith only [D.hw.sweep]])
  have cc:OneLinkPhysical.coefficients w N m D.burn (i+1)=W:=OneLinkMotion.burn_counts w N m D.burn jp (fun l hl=>(D.live l hl).1) i ii
  have at':atTime w N m D.burn (i+1)=⟨Y₀+F₀,Y₀-F₀⟩:=by
    rw [atTime,cc,OneLinkMotion.hidden bounds.2.2.1 bounds.2.2.2.1,ym,fm]
  have center:avg ⟨Y₀+F₀,Y₀-F₀⟩=Y₀:=by dsimp [avg];ring
  have skew':skew ⟨Y₀+F₀,Y₀-F₀⟩=F₀:=by dsimp [skew];ring
  have raw:=physicalViews (m:=m) (b:=D.burn) x D.hw (i+1)
  change obs 0=L*FiveGram.coreReads f _ 0-v*avg (atTime w N m D.burn (i+1)) ∧
    obs 1=L*FiveGram.coreReads f _ 1 ∧ obs 2=L*FiveGram.coreReads f _ 2+u*avg _+_/(1-w.Kx)*skew _ ∧
    obs 3=(atTime w N m D.burn (i+1)).p ∧ obs 4=(atTime w N m D.burn (i+1)).m at raw
  rw [cc,at',center,skew'] at raw
  have core:=FiveGram.oldCore f A e
  refine ⟨raw.1.trans ?_,raw.2.1.trans ?_,raw.2.2.1.trans ?_,raw.2.2.2.1.trans ?_,raw.2.2.2.2.trans ?_⟩
  · rw [core.1]
  · rw [core.2.1]
  · rw [core.2.2]
  · rfl
  · dsimp only [OneLinkBurn.read,OneLinkBurn.Y,Y₀,F₀];ring

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkMotion (multiplierIndex)
open Startup (integerState)
open SeparableLogisticThreeSampleTime (epochs pairs tail noise)
open SeparableLogisticMixedPivots (lower)
variable {c j B:ℝ}
noncomputable section
lemma burnMargin (D:Design c j) (x:X D.δ D.N j) (wide:(10:ℝ)^15≤j)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn) (i:ℕ) (hi:i<D.burn):
    let _w:=physical D.δ D.r D.N j x
    let m:=multiplierIndex D.N j
    let θ:=2/resolution D.N j
    let e:=OneLinkBurn.counter D.N m i
    let X:=integerState D.N i
    let dose:=OneLinkMotion.burnWeights D.N m e X
    let q:=score D.δ D.r j c D.N m D.burn x (i+1)
    ∀l:Fin 5,if dose l=1 then q l≤ -θ else θ≤q l:=by
  intro w m θ e X dose obs
  let N:=D.N
  let δ:=D.δ
  let y:=w.b*Shooting.launch x true
  let z:=w.b*Shooting.launch x false
  let Q:=resolution N j
  let V:=slope N j x
  let U:=-2+17*V/8
  let Y:=OneLinkBurn.Y N m e w.b y z X
  let F:=(y-z)/2*((X.v:ℝ)/N)
  let L:=multiplier D.δ D.r D.N j c x
  let ρ:=tail δ 16384
  let f:=Shooting.projected D.δ D.r x
  have H:=D.hw
  have A:=hardware H x
  have W:=A.2.2.2.2.2.2.2
  have T:=W.checked
  have ja:0<j:=by linarith only [wide]
  have N0:0<(N:ℝ):=by linarith only [H.size]
  have n0:100≤N:=by have :=D.ni;dsimp [N];omega
  have jp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity)
  have T0:=OneLinkMotion.launchData x H
  have mp:0<m:=T0.1
  have yp:=Shooting.launch_range x true
  have zp:=Shooting.launch_range x false
  have bp:0<w.b:=T.bp
  have nn:0≤y:=mul_nonneg bp.le yp.1
  have zn:0≤z:=mul_nonneg bp.le zp.1
  have yu:y≤w.b/64:=by dsimp only [y];linarith only [mul_le_mul_of_nonneg_left yp.2 bp.le]
  have zu:z≤w.b/64:=by dsimp only [z];linarith only [mul_le_mul_of_nonneg_left zp.2 bp.le]
  have live:=D.live i hi
  have tr:=OneLinkBurn.horizon T0.1 T0.2.1 (fun s h=>(D.live s h).1) i hi.le
  have ints:=burnInts n0 live.1 mp T0.2.1 tr
  have tight:=(Startup.chart n0 D.odd D.live i hi.le).1
  have cop:IsCoprime (OneLinkBurn.period N) m:=OneLinkScale.coprime N j D.odd
  have cut:=launchCap D x M
  have ps:=OneLinkBurn.pairSafe n0 D.odd cop live.1 tight live.2 ints.2 mp bp nn zn cut
  have rev:512*(m:ℝ)*max z y≤w.b:=max_comm y z ▸ cut
  have ms:=OneLinkBurn.pairSafe n0 D.odd cop live.1 tight live.2 ints.2 mp bp zn nn rev
  have range:=OneLinkBurn.corridor mp bp.le nn zn (by linarith only [yu,zu]:y+z≤w.b/32) T0.2.2.2.2.2 ints.2 ints.1 tr
  have out:=burnValues D x i hi.le
  have safe:=burnSignal D x
  have qp:0<Q:=by linarith only [show 4≤Q from A.2.2.1]
  have θb:θ≤w.b/(32*(m:ℝ)):= (div_le_div_of_nonneg_right (by norm_num: (2:ℝ)≤16) qp.le).trans safe
  have ek:0<epochs δ:=by
    by_contra! n;have eq:epochs δ=0:=by omega
    have cap:=(SeparableLogisticThreeSampleTime.rounds H.core.pos H.core.tiny).1
    change 1/2^21≤(epochs δ:ℝ)*δ at cap;rw [eq] at cap;norm_num at cap
  have cert:=SeparableLogisticGuardedJunction.cert_of_start D.ni ek H.core H.time (Shooting.gateFit x H.time.noise.le).core (start_core H M)
  have lp:(1:ℝ)/10^9≤L:=A.1
  have kx:w.Kx≤1/(10:ℝ)^15:=one_div_le_one_div_of_le (by norm_num) wide
  have res:=OneLinkScale.resources H.size ja H.fit H.raw yp zp
  have vp:0<V:=res.1
  have vu:V≤1/100:=res.2.1
  have ub:|U|≤2:=by dsimp only [U];rw [abs_le];constructor <;> linarith only [vp,vu]
  have bu:w.b≤1/10^50:=OneLinkMotion.linkBound H.size (by linarith only [wide]) H.fit H.raw yp zp
  have R:|Y|≤2*w.Kx+w.b:=range.1
  have Xv:0≤(X.v:ℝ):=by exact_mod_cast (show 0≤X.v by have:=live.1.2.1;change 1≤X.v at this;omega)
  have XN:(X.v:ℝ)≤N:=by exact_mod_cast live.1.2.2.1
  have frac:(X.v:ℝ)/N≤1:=(div_le_one N0).mpr XN
  have absf:|F|≤w.b:=by
    dsimp only [F];rw [abs_mul,abs_of_nonneg (div_nonneg Xv N0.le),abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    have dif:|y-z|≤w.b/64:=abs_le.mpr ⟨by linarith only [nn,zu],by linarith only [zn,yu]⟩
    have eq:=mul_le_of_le_one_right (show 0≤|y-z|/2 by positivity) frac
    linarith only [dif,eq,bp]
  have hh:|w.h/(1-w.Kx)|≤1:=by
    rw [abs_div,abs_of_pos (by linarith only [kx]:0<1-w.Kx),div_le_one (by linarith only [kx])]
    exact (show |w.h|≤w.b from T.hb).trans (by linarith only [bu,kx])
  have qLarge:(10:ℝ)^30≤Q:=by
    dsimp only [Q,resolution]
    have n1:(1:ℝ)≤N:=by linarith only [H.size]
    have sq:=one_le_pow₀ n1 (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_right sq ja.le,wide]
  have tiny:θ≤2/(10:ℝ)^30:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) qLarge
  have corr:|U*Y+w.h/(1-w.Kx)*F|+θ≤L/50:=by
    have a:|U*Y|≤2*(2*w.Kx+w.b):=by rw [abs_mul];exact mul_le_mul ub R (abs_nonneg _) (by norm_num)
    have q:|w.h/(1-w.Kx)*F|≤w.b:=by rw [abs_mul];simpa using mul_le_mul hh absf (abs_nonneg _) (by norm_num)
    linarith only [abs_add_le (U*Y) (w.h/(1-w.Kx)*F),a,q,tiny,bu,kx,lp]
  have cub:V*(2*w.Kx+w.b)+θ≤L/4:=by
    nlinarith only [mul_le_mul_of_nonneg_right vu (show 0≤2*w.Kx+w.b by positivity [T.kp]),kx,bu,tiny,lp]
  have temp:16/Q≤L*noise δ 16384:=A.2.2.2.2.2.1
  have debt:12*V*w.b≤L*noise δ 16384:=A.2.2.2.2.1
  have fee:2*V*w.b+θ≤L*(δ*ρ/12):=by
    change 12*V*w.b≤L*(ρ*δ/2^20) at debt
    change 16/Q≤L*(ρ*δ/2^20) at temp
    change 2*V*w.b+2/Q≤_
    have nz:0<Q⁻¹:=inv_pos.mpr qp
    rw [div_eq_mul_inv] at temp ⊢
    nlinarith only [temp,debt,nz]
  have signs:=OneLinkBurn.old_signs cert live.1 live.2 (by linarith only [lp]:0<L) vp.le R range.2 cub fee corr
    (by change θ≤L*(δ*ρ/12);nlinarith only [fee,mul_nonneg vp.le bp.le])
  change (if X.t=1 then θ≤_ else _≤ -θ) ∧ _ at signs
  have ss:=signs.1;have sr:=signs.2.1;have sh:=signs.2.2
  let P:=SeparableLogisticMixedBurnScores.pos f X
  change (if X.t=1 ∨ X.t= -1 ∧ SeparableLogisticShiftedBurn.index N X<0 then L*f.score₂ P≤ -θ else θ≤L*f.score₂ P) at sr
  change (if X.t=1 then L*f.score₃ P+U*Y+w.h/(1-w.Kx)*F≤ -θ else θ≤_) at sh
  intro l;fin_cases l <;> dsimp only [obs]
  · erw [out.1];by_cases t:X.t=1 <;> simp [dose,OneLinkMotion.burnWeights,t] at ss ⊢ <;> exact ss
  · erw [out.2.1]
    let cond:=X.t=1 ∨ X.t= -1 ∧ SeparableLogisticShiftedBurn.index N X<0
    change if (if cond then (1:ℝ) else 0)=1 then L*f.score₂ P≤ -θ else θ≤_
    change (if cond then _ else _) at sr
    by_cases t:cond <;> simp [t] at sr ⊢ <;> exact sr
  · erw [out.2.2.1];change if (if X.t=1 then (1:ℝ) else 0)=1 then _≤ -θ else θ≤_
    by_cases t:X.t=1 <;> simp [t] at sh ⊢ <;> exact sh
  · erw [out.2.2.2.1]
    let read:=OneLinkBurn.read N m e w.b y z X
    change if (if OneLinkBurn.residue N m e X<0 then (1:ℝ) else 0)=1 then read≤ -θ else θ≤read
    by_cases t:OneLinkBurn.residue N m e X<0
    · rw [ite_eq_left t,ite_eq_left rfl];exact (ps.1 t).trans (neg_le_neg θb)
    · simp only [ite_eq_right t,zero_ne_one,ite_false];exact θb.trans (ps.2 t)
  · erw [out.2.2.2.2]
    let read:=OneLinkBurn.read N m e w.b z y X
    change if (if OneLinkBurn.residue N m e X<0 then (1:ℝ) else 0)=1 then read≤ -θ else θ≤read
    by_cases t:OneLinkBurn.residue N m e X<0
    · rw [ite_eq_left t,ite_eq_left rfl];exact (ms.1 t).trans (neg_le_neg θb)
    · simp only [ite_eq_right t,zero_ne_one,ite_false];exact θb.trans (ms.2 t)
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
