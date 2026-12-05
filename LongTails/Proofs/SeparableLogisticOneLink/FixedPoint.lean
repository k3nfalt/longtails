import LongTails.Proofs.SeparableLogisticOneLink.Family
import LongTails.Proofs.SeparableLogisticNestedPair.VariableHorizon
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open Shooting (Cube Axis gates)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section

lemma room {δ r N j c:ℝ} (D:Hardware δ r N j c) (x:X δ N j):
    let w:=physical δ r N j x
    let f:=Shooting.projected δ r x
    let v:=slope N j x
    let u:=-2+17*v/8
    let L:=multiplier δ r N j c x
    0<w.Kx ∧ w.Kx≤1/2 ∧ 0≤v ∧ u≤ -1 ∧ |u|≤2 ∧ |w.h|≤w.Kx ∧ 0<L ∧
    0<f.m ∧ f.a∈Set.Ico (0:ℝ) 1 ∧ 0≤f.b ∧ 0≤f.k ∧ 0<f.s ∧
    L*f.z≤1-6*w.Kx ∧ L+w.Kx*v^2≤1 ∧ OneLinkGram.price f L w.Kx v u=c :=by
  intro w f v u L
  have a:=hardware D x
  have W:=a.2.2.2.2.2.2.2.checked
  have z:=(Shooting.gateFit x D.time.noise.le).core
  have C:SeparableLogisticMixedGates.Box f δ:=(D.core.bounds z.1 z.2.1).1
  have m:0<f.m:=D.core.pos.trans_le C.m_range.1
  have bound:=(D.core.bounds z.1 z.2.1).2.1
  change 46/100≤f.s*(N/2) at bound
  have s:0<f.s:=pos_of_mul_pos_left (by linarith only [bound]:0<f.s*(N/2)) (by linarith only [D.size])
  have kp:0<w.Kx:=W.kp
  have ku:w.Kx≤1/100:=by change 1/j≤1/100; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [D.sweep])
  have jp:0<j:=by linarith only [D.sweep]
  have res:=OneLinkScale.resources D.size jp D.fit D.raw (Shooting.launch_range x true) (Shooting.launch_range x false)
  have vn:0<v:=res.1
  have vs:v≤1/100:=res.2.1
  have up:u≤ -1:=by dsimp [u];linarith only [vs]
  have h:|w.h|≤w.b:=W.hb
  have k:100*w.b≤w.Kx:=W.bk
  have bp:0<w.b:=W.bp
  have L0:0<L:=by linarith only [a.1]
  have Lcap:L≤1/2:=a.2.1
  have fz:f.z≤1:=C.diag.2
  have k2:w.Kx*v^2≤w.Kx:=mul_le_of_le_one_right kp.le (by nlinarith only [sq_le_sq' (show -(1:ℝ)≤v by linarith) (show v≤1 by linarith)])
  have fee:=OneLinkGram.feeInterval D.core z.1 z.2.1 vn.le vs
  have wp:0<baseFee δ r N j x:=(by positivity [D.core.pos]:0<1/(2*δ)).trans_le fee.1
  have ik:1/w.Kx=j:=by change 1/(1/j)=j;simp
  have pos:=OneLinkGram.calibrate kp wp (show 1/w.Kx<c by rw [ik];linarith only [D.cap,jp])
  have u':1-u=3-17*v/8:=by unfold u;ring
  have eq:OneLinkGram.price f L w.Kx v u=c:=by
    dsimp only [OneLinkGram.price];rw [u']
    change 1/w.Kx+baseFee δ r N j x/L=c
    rw [ik] at pos ⊢;exact pos.2
  refine ⟨kp,by linarith,vn.le,up,abs_le.mpr ⟨by dsimp [u];linarith,by linarith⟩,by linarith,L0,m,?_,
    by linarith only [C.first.1],by linarith only [C.multiple.1],s,?_,by linarith only [k2,ku,Lcap],eq⟩
  · rw [C.angle];exact ⟨by linarith only [D.core.tiny],by linarith only [D.core.pos]⟩
  · linarith only [mul_le_of_le_one_right L0.le fz,Lcap,ku]

lemma matrix_unit {δ r N j c:ℝ} (D:Hardware δ r N j c) (x:X δ N j) (i l:Fin 5):
    |matrix δ r N j c x i l|≤1:=by
  let w:=physical δ r N j x
  let f:=Shooting.projected δ r x
  let v:=slope N j x
  let u:=-2+17*v/8
  let L:=multiplier δ r N j c x
  obtain ⟨kp,ku,_,_,ub,hs,pos,mp,_,_,_,sp,rm,room',_⟩:=room D x
  let rows:=OneLinkGram.row f L w.Kx v u w.h
  have old:=entry_eq f mp.le sp.le i l
  have eq:matrix δ r N j c x i l=inner ℝ (rows i) (rows l):=by
    rw [OneLinkGram.rowGram f kp.le (ku.trans_lt (by norm_num)) pos.le]
    change _*subentry f i l+_+_=_*inner ℝ _ _+_+_
    rw [old]
  have bd:=(OneLinkGram.radius_bounds f kp ku pos ub hs mp.le sp rm room').1
  rw [eq]
  exact (abs_real_inner_le_norm ..).trans ((mul_le_mul (bd i) (bd l) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

lemma dataset {p:LongTails.Setups.SeparableLogisticLossGD.Params} {δ r N j c:ℝ}
    (D:Hardware δ r N j c) (x:X δ N j) (hn:(p.n:ℕ)=5) {g:ℝ}
    (gp:0<g) (rp:0<p.R) (gam:p.R*g=p.γ) (cost:c*g^2=1):
    let w:=physical δ r N j x
    let f:=Shooting.projected δ r x
    let v:=slope N j x
    let I:=OneLinkGram.data hn f (multiplier δ r N j c x) w.Kx v (-2+17*v/8) w.h
    LongTails.Setups.SeparableLogisticLossGD.margin I=p.γ ∧
      LongTails.Setups.SeparableLogisticLossGD.radius I=p.R:=by
  intro w f v I
  obtain ⟨kp,ku,vp,un,ub,hs,scale,mp,ang,bp,km,sp,rm,room',price⟩:=room D x
  exact OneLinkGram.exact hn f kp ku vp un ub hs scale mp ang bp km mp.le sp rm room' gp rp gam (by rw [price];exact cost)

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open Shooting (Cube Axis gates)
open SeparableLogisticBoxInverse (odds)
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section
abbrev A (δ j:ℝ):=Axis (epochs δ) (pairs δ 16384) (sweepLength j)
abbrev F (δ j:ℝ):=Pivot (epochs δ) (pairs δ 16384) (sweepLength j)

def target (δ r j c B:ℝ) (N m:ℤ) (burn:ℕ) (x:X δ N j) (p:F δ j):=
  odds (OneLink.weight (physical δ r N j x) p)/B-err δ r j c B N m burn x p

def feedback (δ r j c B:ℝ) (N m:ℤ) (burn:ℕ) (x:X δ N j):A δ j→ℝ:=
  let w:=physical δ r N j x
  let z:=OneLink.after w (epochs δ*pairs δ 16384)
  let a:=(gates x).source.target δ r ((N:ℝ)/2)
  let v:=target δ r j c B N m burn x
  Sum.elim ![a 0,a 1,a 2,z.p/w.b,z.m/w.b] (fun p=>match p with
    | .core k h=>(v p-OneLink.offset w k h)/multiplier δ r N j c x
    | _=>v p)

variable {δ r j c B:ℝ} {N m:ℤ} {burn:ℕ}
lemma minWeight (D:Hardware δ r N j c) (x:X δ N j):
    let w:=physical δ r N j x
    ∀p,1/resolution N j≤OneLink.weight w p ∧ OneLink.weight w p≤3/4 ∧
      (∀ k s h plus,p=.aux k s h plus→OneLink.weight w p≤1/4):=by
  intro w p
  let Q:=resolution N j
  let m:=lower δ (pairs δ 16384)
  have z:=hardware D x
  have W:=z.2.2.2.2.2.2.2
  have lo:64/Q≤w.b^2*m/8192:=z.2.2.2.1
  have bounds:=OneLink.amp W p
  have bpos:0<w.b:=W.checked.bp
  have b1:w.b≤1:=by have a:100*w.b≤w.Kx:=W.checked.bk;have u:w.Kx≤1/10:=W.checked.ku;linarith only [a,u]
  have mm:0<m:=W.checked.positive
  have mono:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_right bpos.le b1) mm.le
  have qpos:0<Q:=by linarith only [z.2.2.1]
  have q1:1/Q≤64/Q:=div_le_div_of_nonneg_right (by norm_num) qpos.le
  exact ⟨q1.trans (lo.trans ((by nlinarith only [mono]:w.b^2*m/8192≤w.b*m/8192).trans bounds.1)),bounds.2⟩

lemma target_cont (D:Hardware δ r N j c) (p:F δ j):
    Continuous (fun x:X δ N j=>target δ r j c B N m burn x p):=by
  have cw:=physical_cont (J:=sweepLength j) (t:=1/resolution N j) D.core D.time D.size (by linarith only [D.sweep])
  have w:=OneLink.weight_cont cw p
  let f:=fun x:X δ N j=>OneLink.weight (physical δ r N j x) p
  have positive (x:X δ N j):0<f x:=by
    have u:=minWeight D x p
    have four:4≤resolution (N:ℝ) j:=(hardware D x).2.2.1
    exact (one_div_pos.mpr (by linarith only [four])).trans_le u.1
  have top (x:X δ N j):0<1-f x:=by have u: f x≤3/4:=(minWeight D x p).2.1;linarith
  exact (((((continuous_const.sub w).div w (fun x=>(positive x).ne')).log (fun x=>(div_pos (top x) (positive x)).ne')).div_const B).sub (err_cont D.core D.time D.size (by linarith only [D.sweep]) _ _))

lemma target_bound (D:Hardware δ r N j c) (hot:ThermalResolution.heat (resolution N j)≤B)
    (len:(OneLinkVisits.total burn (epochs δ) (pairs δ 16384) (sweepLength j):ℝ)≤(resolution N j)^2)
    (x:X δ N j) (p:F δ j): |target δ r j c B N m burn x p|≤1/resolution N j ∧
    (OneLink.weight (physical δ r N j x) p≤1/4→0≤target δ r j c B N m burn x p):=by
  let Q:=resolution (N:ℝ) j
  have q4:4≤Q:=(hardware D x).2.2.1
  have bp:0≤B:=le_trans (by linarith only [q4]) (ThermalResolution.above (by linarith only [q4]) hot)
  let a:=OneLinkVisits.address burn p
  have rng:(a.1:ℝ)≤Q^2:=(Nat.cast_le.mpr (OneLinkVisits.address_bound burn p).le).trans len
  have er:=ghost_bound bp (1/Q) (fun z i=>(OneLinkVisits.label (K:=epochs δ) (P:=pairs δ 16384) (J:=sweepLength j) N m burn z i).tail) (matrix_unit D x) (score δ r j c N m burn x) a.1 a.2
  have ok:|err δ r j c B N m burn x p|≤1/(10*B):=er.trans (ThermalResolution.tail (by linarith only [q4]) hot rng)
  have w:=minWeight D x p
  exact ThermalResolution.inverse q4 hot w.1 w.2.1 ok

lemma maps (D:Hardware δ r N j c) (hot:ThermalResolution.heat (resolution N j)≤B)
    (len:(OneLinkVisits.total burn (epochs δ) (pairs δ 16384) (sweepLength j):ℝ)≤(resolution N j)^2)
    (x:X δ N j):feedback δ r j c B N m burn x∈X δ N j:=by
  let w:=physical δ r N j x
  let L:=multiplier δ r N j c x
  let Q:=resolution (N:ℝ) j
  let τ:=noise δ 16384
  let V:=slope N j x
  have a:=hardware D x
  have W:=a.2.2.2.2.2.2.2
  have Lp:0<L:=by linarith only [a.1]
  have bpos:0<w.b:=W.checked.bp
  have inv:w.b/w.Kx=V:=by change (V/j)/(1/j)=V;field_simp [ne_of_gt (show 0<j by linarith only [D.sweep])]
  have q4:4≤Q:=a.2.2.1
  have err:16*(1/Q)≤L*τ:=by simpa only [←mul_div_assoc,mul_one] using a.2.2.2.2.2.1
  have debt:12*V*w.b≤L*τ:=a.2.2.2.2.1
  have co (k g):|OneLink.offset w k g|≤L*τ/2:=by
    have h:=OneLink.correction W k g;rw [inv] at h
    exact h.trans (max_le (by linarith only [debt]) (by linarith only [err,(one_div_pos.mpr (by linarith only [q4]:0<Q))]))
  let s:=OneLink.after w (epochs δ*pairs δ 16384)
  have fg:= (OneLink.windowCharts W).1 _ le_rfl
  have cap:s.p+s.m≤w.b/64:=fg.2.2
  have p0:0≤s.p:=fg.1
  have m0:0≤s.m:=fg.2.1
  have fit (u:ℝ) (n:0≤u) (l:u≤w.b/64):0≤u/w.b ∧ u/w.b≤1/64:=
    ⟨div_nonneg n bpos.le,(div_le_iff₀ bpos).mpr (by linarith only [l])⟩
  have top:=SeparableLogisticShiftedOutput.target_box D.core D.time _ (Shooting.gateFit x D.time.noise.le).core
  have check (i:A δ j):Shooting.low τ (1/Q) i≤feedback δ r j c B N m burn x i ∧ feedback δ r j c B N m burn x i≤Shooting.high τ (1/Q) i:=by
    cases i with
    | inl i=>
      fin_cases i
      · exact abs_le.mp top.1
      · exact abs_le.mp top.2.1
      · exact top.2.2
      · exact fit _ p0 (by linarith only [cap,m0])
      · exact fit _ m0 (by linarith only [cap,p0])
    | inr p=>
      have u:=target_bound (m:=m) D hot len x p
      cases p with
      | joint k plus=>exact abs_le.mp u.1
      | aux k s h plus=>exact ⟨u.2 ((minWeight D x _).2.2 k s h plus rfl),(abs_le.mp u.1).2⟩
      | core k g=>
        apply abs_le.mp
        change |(target δ r j c B N m burn x _-OneLink.offset w k g)/L|≤τ
        rw [abs_div,abs_of_pos Lp,div_le_iff₀ Lp]
        apply (abs_sub ..).trans
        nlinarith only [u.1,co k g,err,one_div_pos.mpr (by linarith only [q4]:0<Q)]
  exact ⟨fun i=>(check i).1,fun i=>(check i).2⟩

lemma fixed (D:Hardware δ r N j c) (hot:ThermalResolution.heat (resolution N j)≤B)
    (len:(OneLinkVisits.total burn (epochs δ) (pairs δ 16384) (sweepLength j):ℝ)≤(resolution N j)^2):
    ∃x:X δ N j,feedback δ r j c B N m burn x=x.val:=by
  let Q:=resolution (N:ℝ) j
  have qp:0<Q:=by dsimp [Q,resolution];positivity [show 0<(N:ℝ) by linarith only [D.size],show 0<j by linarith only [D.sweep]]
  apply Shooting.simultaneous D.time.noise.le (one_div_pos.mpr qp).le _ _ (maps D hot len)
  intro i
  have cw:=physical_cont (J:=sweepLength j) (t:=1/Q) D.core D.time D.size (by linarith only [D.sweep])
  cases i with
  | inl i=>
    have z:=OneLink.after_cont cw (epochs δ*pairs δ 16384)
    have nb (x:X δ N j):(physical δ r N j x).b≠0:=(hardware D x).2.2.2.2.2.2.2.checked.bp.ne'
    fin_cases i
    · exact Shooting.targetContinuous D.core D.time 0
    · exact Shooting.targetContinuous D.core D.time 1
    · exact Shooting.targetContinuous D.core D.time 2
    · exact z.1.div cw.b nb
    · exact z.2.div cw.b nb
  | inr p=>
    cases p with
    | aux k s h plus=>exact target_cont D _
    | joint k plus=>exact target_cont D _
    | core k g=>
      have L0 (x:X δ N j):multiplier δ r N j c x≠0:=by
        have z:1/(10:ℝ)^9≤multiplier δ r N j c x:=(hardware D x).1
        linarith only [z]
      exact ((target_cont D _).sub (OneLink.offset_cont cw k g)).div (mult_cont D.core D.time D.size) L0

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open SeparableLogisticMixedBurn (State Good terminal)
open Startup (integerState)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section

structure Design (c j:ℝ) where
  N : ℤ
  δ:ℝ
  r:ℝ
  burn:ℕ
  odd:Odd N
  ni:100000≤N
  hn:(N:ℝ)≤c
  hw:Hardware δ r N j c
  term:terminal N (integerState N burn)
  live:∀i<burn,Good N (integerState N i) ∧ ¬terminal N (integerState N i)
  length:j*c^2/10^22<(OneLinkVisits.total burn (epochs δ) (pairs δ 16384) (sweepLength j):ℝ)
  high:(OneLinkVisits.total burn (epochs δ) (pairs δ 16384) (sweepLength j):ℝ)≤(resolution N j)^2

lemma design {c j:ℝ} (cbig:(10:ℝ)^110≤c) (jb:1000≤j) (js:10^9*j≤c):Nonempty (Design c j):=by
  let orig:=c/10^6
  have big:10^9≤orig:=by dsimp [orig];linarith only [cbig]
  obtain ⟨u,pos,lo,hi⟩:=SeparableLogisticShiftedScale.select_size big
  let N:ℤ:=2*(u:ℤ)+1
  have cast:(N:ℝ)=2*(u:ℝ)+1:=by dsimp [N];push_cast;ring
  rw [←cast] at pos lo hi
  let δ:=1/(107*(N:ℝ)+1)
  let r:=1/(orig-2/δ)
  have S:SeparableLogisticShiftedShape.Scale δ r ((N:ℝ)/2):=SeparableLogisticShiftedShape.scale pos lo hi
  have dn:0<107*(N:ℝ)+1:=by linarith only [pos]
  have eq:δ*(107*(N:ℝ)+1)=1:=by dsimp [δ];field_simp
  have cl:4520/1000≤orig*δ:=by simpa only [δ,one_div,div_eq_mul_inv,one_mul] using lo
  have cu:orig*δ≤4524/1000:=by simpa only [δ,one_div,div_eq_mul_inv,one_mul] using hi
  have pitch:(10:ℝ)^6≤c*δ ∧ c*δ≤10^7:=by dsimp only [orig] at cl cu;constructor <;> linarith only [cl,cu]
  have nlo:=(le_div_iff₀ dn).mp lo
  have nhi:=(div_le_iff₀ dn).mp hi
  dsimp only [orig] at nlo nhi
  have np:0<(N:ℝ):=by linarith only [pos]
  have jp:0<j:=by linarith only [jb]
  have cp:0<c:=by linarith only [cbig]
  have cn:c≤10^9*(N:ℝ):=by linarith only [nhi,pos]
  have nc:(N:ℝ)≤c:=by linarith only [nlo,pos]
  have JN:j≤N:=by linarith only [js,cn]
  have ni:(100000:ℤ)≤N:=by exact_mod_cast pos
  have good:Good N ⟨-1,1,1⟩:=by
    refine ⟨by decide,le_rfl,by change 1≤N;omega,le_rfl,?_,⟨u,?_⟩,⟨0,by decide⟩,by intro h;contradiction⟩
    · change 1-1≤6*N;omega
    · change 1=N-2*(u:ℤ);dsimp only [N];ring
  obtain ⟨b,bcap,term,live⟩:=SeparableLogisticPivotActions.choice (show 2≤N by omega) _ good
  have bu:(b:ℤ)≤24*N+10:=by dsimp only [SeparableLogisticMixedBurn.rank] at bcap;omega
  have br:(b:ℝ)≤24*(N:ℝ)+10:=by exact_mod_cast bu
  have dc:=Shooting.resource_scales S (by linarith only [cbig]:(10:ℝ)^100≤c) le_rfl pos nc cn pitch.1
  let A:=epochs δ
  let P:=pairs δ 16384
  let J:=sweepLength j
  let old:=SeparableLogisticPivotClock.length b A P
  let T:=OneLinkVisits.total b A P J
  have raw:(10:ℝ)^100≤(N:ℝ)*j:=by nlinarith only [cbig,cn,mul_le_mul_of_nonneg_left jb np.le]
  have H:Hardware δ r N j c:=⟨S,dc.time,by linarith only [pos],jb,JN,raw,by linarith only [js,jb],⟨by linarith only [pitch.1],pitch.2⟩,eq⟩
  have p0:(16:ℝ)≤P*δ:=by have d:=(SeparableLogisticThreeSampleTime.depth S.pos S.tiny (show (16384:ℝ)≤16384 by norm_num)).2.2;change 16384≤P*(1024*δ) at d;linarith only [d]
  have a0:(1:ℝ)/2^21≤A*δ:=(SeparableLogisticThreeSampleTime.rounds S.pos S.tiny).1
  have dt:=pow_le_pow_left₀ (mul_nonneg cp.le S.pos.le) pitch.2 2
  have ap:0≤(A:ℝ)*P:=by positivity
  have aa:=mul_le_mul a0 p0 (by norm_num:(0:ℝ)≤16) (mul_nonneg (Nat.cast_nonneg _) S.pos.le)
  have ub:=mul_le_mul_of_nonneg_left dt ap
  have aa':=mul_le_mul_of_nonneg_right aa (sq_nonneg c)
  have count:c^2≤10^20*((A:ℝ)*P):=by nlinarith only [ub,aa']
  have Jl:9*j/5≤(J:ℝ):=Nat.le_ceil _
  have Jh:(J:ℝ)≤9*j/5+1:=(Nat.ceil_lt_add_one (by positivity:0≤9*j/5)).le
  have calcLo:A*P*J≤T:=by dsimp only [T,OneLinkVisits.total,OneLinkClock.width,OneLinkClock.stride];nlinarith only [Nat.zero_le (A*P*J),Nat.zero_le (A*P),Nat.zero_le A,Nat.zero_le b]
  have low:j*c^2/10^22<(T:ℝ):=by
    have t:(A:ℝ)*P*J≤T:=by exact_mod_cast calcLo
    nlinarith only [mul_le_mul_of_nonneg_left count jp.le,mul_le_mul_of_nonneg_left Jl ap,t,mul_pos jp (sq_pos_of_pos cp)]
  have high:T≤old*(2*J+2):=by
    have bnd:=Nat.mul_le_mul_left (b+1) (show 1≤2*J+2 by omega)
    dsimp only [T,OneLinkVisits.total,OneLinkClock.width,OneLinkClock.stride,old,SeparableLogisticPivotClock.length,SeparableLogisticPivotClock.width]
    nlinarith only [bnd,Nat.zero_le (A*P),Nat.zero_le (A*P*J),Nat.zero_le (A*J),Nat.zero_le A]
  have oc:=SeparableLogisticCorrectedTime.count S.pos S.tiny (show (16384:ℝ)≤16384 by norm_num) pos eq (show 4≤c*δ by linarith only [pitch.1]) br
  change (old:ℝ)≤2*c^2*16384 at oc
  have t:(T:ℝ)≤old*(2*(J:ℝ)+2):=by exact_mod_cast high
  have cap:(2*(J:ℝ)+2)≤5*j:=by linarith only [Jh,jb]
  have ans:(T:ℝ)≤resolution (N:ℝ) j:=by
    have cq:=pow_le_pow_left₀ cp.le cn 2
    have p:=mul_le_mul oc cap (by positivity:0≤2*(J:ℝ)+2) (by positivity)
    dsimp only [resolution]
    nlinarith only [t,p,mul_le_mul_of_nonneg_right cq jp.le,mul_nonneg (sq_nonneg (N:ℝ)) jp.le]
  have large:1≤resolution (N:ℝ) j:=by
    dsimp only [resolution]
    nlinarith only [mul_le_mul_of_nonneg_left raw np.le,pos]
  exact ⟨⟨N,δ,r,b,⟨u,rfl⟩,ni,nc,H,term,live,low,ans.trans (by nlinarith only [mul_le_mul_of_nonneg_right large (zero_le_one.trans large)])⟩⟩

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open Shooting (Cube Axis gates launch gateFit projected embedOld)
open SeparableLogisticShiftedCalibration (gateLog inverse)
open SeparableLogisticShiftedScale (base)
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticBoxInverse (odds)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
variable {K P J:ℕ} {δ τ t j r c B:ℝ} {N m:ℤ} {burn:ℕ}
noncomputable section
def Matches (x:X δ N j) (r c B:ℝ) (m:ℤ) (burn:ℕ):Prop:= feedback δ r j c B N m burn x=x.val
lemma start_core {x : X δ N j} (S : Hardware δ r N j c)
    (M : Matches x r c B m burn) :
    let v := (N:ℝ)/2
    let w := (gates x).source
    let f := projected δ r x
    w.state δ r v (epochs δ)=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v := by
  intro v w f
  let q:=w.state δ r v (epochs δ)
  have fit:= (gateFit x S.time.noise.le).core
  have C := (S.core.bounds fit.1 fit.2.1).1
  have vp : 0<v := by dsimp [v];linarith only [S.size]
  have mp : 0<f.m := S.core.pos.trans_le C.m_range.1
  have s0 : -q.x/(v*δ^2)=w.β := congrFun M (.inl 0)
  have s1 : -q.y/(f.m*v*δ)=w.κ := congrFun M (.inl 1)
  have s2 : f.s*v+w.A-q.h=w.A := congrFun M (.inl 2)
  have B0 := (div_eq_iff (by positivity [S.core.pos] : v*δ^2≠0)).mp s0
  have B1 := (div_eq_iff (by positivity [S.core.pos] : f.m*v*δ≠0)).mp s1
  change q=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v
  obtain ⟨e₁,e₂,e₃⟩ := f.junction v
  ext
  · rw [e₁];change q.x=(8-7*(1-δ)-(base δ+δ^2*w.β))*v-1/2
    have off : (1-base δ)*(2*v)=1-7*δ*(2*v) := S.core.offset
    nlinarith only [B0,off]
  · rw [e₂];change q.y=f.m*(7-(7+δ*w.κ))*v
    nlinarith only [B1]
  · rw [e₃];linarith only [s2]

lemma start_hidden {x : X δ N j} (S : Hardware δ r N j c) (M : Matches x r c B m burn) :
    let w := physical δ r N j x
    let start:=OneLink.after w (epochs δ*pairs δ 16384)
    start.p=w.b*launch x true ∧ start.m=w.b*launch x false := by
  intro w start
  have p : start.p/w.b=launch x true := congrFun M (.inl 3)
  have m : start.m/w.b=launch x false := congrFun M (.inl 4)
  have nz : w.b≠0 := (hardware S x).2.2.2.2.2.2.2.checked.bp.ne'
  exact ⟨((div_eq_iff nz).mp p).trans (mul_comm ..),((div_eq_iff nz).mp m).trans (mul_comm ..)⟩

def prescribed (δ r j c : ℝ) (N : ℤ) (x : X δ N j) : F δ j→ℝ
  | .core k a => multiplier δ r N j c x*gateLog ((gates x).source.inputs k) a+
      OneLink.offset (physical δ r N j x) k a
  | .joint k plus => if plus then ((gates x).mid k).p else ((gates x).mid k).m
  | .aux k s j plus => (gates x).smallRead k s j plus

lemma coreAddress (x : Cube K P J τ t) (k : Fin K) (a : Gate P) :
    gateLog ((gates x).source.inputs k) a=x.val (.inr (.core k a)) := by
  cases a with
  | third | initial => simp [gateLog,gates,SeparableLogisticShiftedShooting.tape,
      SeparableLogisticShiftedShooting.fill,SeparableLogisticShiftedShooting.read,embedOld]
  | pair i fst => cases fst <;> simp [gateLog,gates,SeparableLogisticShiftedShooting.tape,
      SeparableLogisticShiftedShooting.fill,SeparableLogisticShiftedShooting.read,embedOld]

lemma matched_read {x : X δ N j} (S : Hardware δ r N j c)
    (M : Matches x r c B m burn) (p : F δ j) :
    prescribed δ r j c N x p + err δ r j c B N m burn x p =
    odds ((OneLink.weight (physical δ r N j x) p))/B := by
  have eq := congrFun M (.inr p)
  let w:=physical δ r N j x
  let V:=multiplier δ r N j c x
  let E:=err δ r j c B N m burn x
  have nz : V≠0 := (lt_of_lt_of_le (by norm_num : 0<(1:ℝ)/10^9) (hardware S x).1).ne'
  cases p with
  | core k a =>
    change (odds (OneLink.weight w (.core k a))/B-E (.core k a)-OneLink.offset w k a)/V=x.val _ at eq
    change V*gateLog ((gates x).source.inputs k) a+OneLink.offset w k a+E (.core k a)=_
    rw [coreAddress]
    have t := (div_eq_iff nz).mp eq
    change _ = odds (OneLink.weight w (.core k a))/B
    linarith only [t,mul_comm V (x.val (.inr (.core k a)))]
  | joint k plus =>
    cases plus <;> change odds (OneLink.weight w _)/B-E _=x.val _ at eq <;>
      change x.val _+E _=odds (OneLink.weight w _)/B <;> linarith only [eq]
  | aux k s j plus =>
    change odds (OneLink.weight w _)/B-E _=x.val _ at eq
    change x.val _+E _=odds (OneLink.weight w _)/B
    linarith only [eq]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
