import LongTails.Proofs.SeparableLogisticTower.Transport
import LongTails.Proofs.SeparableLogisticNestedLifts.Matched

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
set_option exponentiation.threshold 1024

structure Five where
  K:ℕ
  P:ℕ
  N:ℤ
  b:ℕ
  v:ℝ
  δ:ℝ
  r:ℝ
  τ:ℝ
  Q:ℝ
  B:ℝ
  H:ℝ
  d:ℝ
  depth:ℕ
  price:ℕ→ℝ

variable (e:Five)
def Five.J:=sweepLength e.v
abbrev Five.I:=Shooting.Axis e.K e.P e.J
def Five.layout:Layout e.I where
  low:=Shooting.low e.τ (1/e.Q)
  high:=Shooting.high e.τ (1/e.Q)
  r:=e.depth
  C:=Dates.count e.K e.P e.J
  N:=e.N.toNat
  m:=4
  P:=e.d
  s:=launchMass e.N
  q:=e.price
  f:=Dates.time e.b e.P e.J

abbrev Five.X:=e.layout.X
def Five.core (x:e.X):Shooting.Controls e.K e.P e.τ e.v e.Q:=
  ⟨fun i=>x.val (.inl i),fun i=>x.property.1 (.inl i),fun i=>x.property.2 (.inl i)⟩
def Five.model (x:e.X):=physical e.δ e.r e.N e.v (e.core x)
def Five.family:Tower.Family e.layout 5 where
  B:=e.B
  H:=e.H
  price:=e.v
  bits:=tailAt (K:=e.K) (P:=e.P) (J:=e.J) e.N e.b
  G:=fun x=>gramAt e.δ e.r e.N e.v (e.core x)
  w:=fun x t i=>(e.model x).amount ((e.model x).calendarMark e.N e.b t i)
  mass:=fun x=>reversedWeight (e.model x) e.N e.b

structure SeedData (e:Five):Prop where
  scales:Scales e.δ e.r e.N e.v e.τ e.Q e.P e.K
  large:(10:ℝ)^100≤e.v
  cheap:10^200*e.v≤e.price 0
  lo:e.v≤10^9*(e.N:ℝ)
  kp:0<e.K
  pp:0<e.P
  calibrated:e.Q=Shooting.resolution e.v e.v
  len:(ExpandedClock.horizon e.b e.K e.P e.J:ℝ)≤e.v^4

lemma SeedData.jp (Z:SeedData e):0<e.J:=Nat.ceil_pos.mpr (by have:=Z.large;positivity)

structure ReadyFive (e:Five):Prop where
  seed:SeedData e
  physics:Physical e.layout
  cap:e.v≤e.d
  more:0<e.depth
  heat:100000*e.d^(4+2*e.depth)≤e.H
  hot:ThermalResolution.heat e.H≤e.B

lemma Five.core_cont:Continuous e.core:=by
  have v(i:e.layout.Axis):Continuous (fun x:e.X=>x.val i):=(continuous_apply i).comp continuous_subtype_val
  exact (continuous_pi (fun i=>v (.inl i))).subtype_mk _

variable {e}
lemma ReadyFive.sharp_floor (Z:ReadyFive e) (depth:0<e.depth) (x:e.X):
    1/e.d^2≤(e.model x).b*SeparableLogisticMixedPivots.lower e.δ e.P/8192:=by
  let S:=Z.seed.scales
  let w:=e.model x
  let u:=w.b*SeparableLogisticMixedPivots.lower e.δ e.P/8192
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have dp:0<e.d:=vp.trans_le Z.cap
  have qp:0<e.Q:=by linarith only [S.large]
  have gain:64/e.Q≤w.b*u:=heat_gain S (e.core x)
  have pc:=physicalPrice S.core S.size S.separated S.time.noise.le (e.core x)
  have st:=source S.size (e.core x)
  have bk:w.b≤priceScale e.δ e.r e.N e.v (e.core x):=by
    exact mul_le_of_le_one_right pc.1.le (by linarith only [st.2.2.2.1])
  have bv:e.v*w.b≤2:=(mul_le_mul_of_nonneg_left bk vp.le).trans (by linarith only [pc.2.2.2.1])
  have up:0≤u:=(one_div_pos.mpr (pow_pos vp 4)).le.trans (min_weight S (e.core x))
  have high:10^200*e.v≤e.d:=Z.seed.cheap.trans (Z.physics.sched 0 depth).2.1
  have den:e.Q≤e.d^2*e.v:=by
    rw [Z.seed.calibrated]
    dsimp only [Shooting.resolution]
    apply mul_le_mul_of_nonneg_right _ vp.le
    have sq:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤10^200*e.v) high 2
    nlinarith only [sq,sq_nonneg e.v]
  have A:=mul_le_mul_of_nonneg_right ((div_le_iff₀ qp).mp gain) vp.le
  have D:=mul_le_mul_of_nonneg_right bv (mul_nonneg up qp.le)
  have E:=mul_le_mul_of_nonneg_left den (show 0≤2*u by positivity)
  change 1/e.d^2≤u
  apply (div_le_iff₀ (pow_pos dp 2)).mpr
  apply le_of_mul_le_mul_right _ vp
  nlinarith only [A,D,E,vp]

lemma ReadyFive.sharp_mass (Z:ReadyFive e) (depth:0<e.depth) (x:e.X) {h:ℕ} (hc:h<e.layout.C):
    1/e.d^2≤e.family.mass x h:=(Z.sharp_floor depth x).trans
      (reversedBounds (tuned Z.seed.scales (e.core x)) e.N e.b h hc Z.seed.pp Z.seed.jp).1

lemma ReadyFive.bounded (A:ReadyFive e):Certified e.family:=by
  let Z:=A.seed
  have core:=Z.scales
  have vp:0<e.v:=by linarith only [Z.large]
  have vc:=physicalContinuous core.core core.time core.size vp core.separated (t:=1/e.Q) («J»:=e.J)
  have wcont(t i):Continuous (fun x:e.X=>e.family.w x t i):=by
    have eq(x:e.X):e.family.w x t i=(e.model x).coefficients e.N e.b (t+1) i-(e.model x).coefficients e.N e.b t i:=by
      simp only [Model.coefficients,add_sub_cancel_left];rfl
    simp only [eq]
    exact ((coef_cont vc e.N e.b (t+1) i).comp e.core_cont).sub ((coef_cont vc e.N e.b t i).comp e.core_cont)
  have tot(t):Continuous (fun x:e.X=>Dates.cumulative (e.model x) e.N e.b t):=continuous_finsetSum _ (fun i _=>(coef_cont vc e.N e.b t i).comp e.core_cont)
  have ending:e.layout.f e.layout.C=ExpandedClock.horizon e.b e.K e.P e.J:=Dates.endDate e.b e.K e.P e.J Z.pp Z.jp
  have PP:10^6≤e.d:=A.physics.price
  have one:1≤e.d:=by linarith only [PP]
  refine ⟨A.physics,by change (5:ℝ)≤e.d;linarith only [PP],?_,A.heat,(fun depth x _ h=>A.sharp_mass depth x h),A.hot,vp.le,?_,?_,?_,wcont,?_,?_,?_,?_⟩
  · rw [ending]
    exact Z.len.trans ((pow_le_pow_left₀ vp.le A.cap 4).trans (pow_le_pow_right₀ one (by decide)))
  · intro _
    change 1024*e.v≤e.price 0
    linarith only [Z.cheap,vp]
  · intro x
    exact gram_unit core.core core.time core.size core.separated (e.core x)
  · intro i j
    exact (readout_cont core.core core.time core.size vp core.separated (fun _ a=>if a=i then 1 else 0) (fun _=>continuous_const) j).comp e.core_cont
  · intro h
    exact (tot _).sub (tot _)
  · intro x t i
    let M:=tuned core (e.core x)
    change 0≤(e.model x).amount ((e.model x).calendarMark e.N e.b t i)
    cases (e.model x).calendarMark e.N e.b t i with
    | half=>norm_num [Model.amount]
    | sat b=>cases b <;>norm_num [Model.amount]
    | gate p=>exact (div_nonneg (mul_nonneg M.bp.le M.positive.le) (by norm_num)).trans (Model.all_weights M p).1
  · intro x h hc
    have id(t):cumulative (e.family.w x) t=Dates.cumulative (e.model x) e.N e.b t:=baseMass ..
    rw [id,id]
    change Dates.cumulative _ _ _ (e.layout.f (e.layout.C-1-(e.layout.C-1-h)+1))-Dates.cumulative _ _ _ (e.layout.f (e.layout.C-1-(e.layout.C-1-h)))=_
    rw [show e.layout.C-1-(e.layout.C-1-h)=h by omega]
  · intro x h hc
    have M:=tuned core (e.core x)
    exact ⟨(one_div_le_one_div_of_le (pow_pos vp 4) (pow_le_pow_left₀ vp.le A.cap 4)).trans
      ((min_weight core (e.core x)).trans ((reversedBounds M e.N e.b h hc Z.pp Z.jp).1)),
      (Dates.payment M e.N e.b (e.layout.C-1-h) (show e.layout.C-1-h<e.layout.C by omega) Z.pp Z.jp).2⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticBoxInverse (odds)
noncomputable section
set_option exponentiation.threshold 1024

variable (e:Five)
def Five.day (t:ℕ):=inherited e.layout.C e.layout.f e.layout.J t e.depth
def Five.axis (i:Fin 5):=index i e.depth
def Five.target (x:e.X) (p:Pivot e.K e.P e.J):=
  let s:=sourceAddress e.b p
  let A:=e.family.A x
  (odds ((e.model x).weight p)/e.B-e.family.error x (e.day s.1) (e.axis s.2)-drift A s.1 e.depth)/(multiplier A e.depth)
def Five.root (x:e.X):=adjustOld e.δ e.r e.v e.B e.N e.b (e.core x) (e.target x)

variable {e}
lemma ReadyFive.posB (Z:ReadyFive e):0<e.B:=by
  have hp:4≤e.H:=Z.bounded.Hpos
  exact (by linarith only [hp]:0<e.H).trans_le (ThermalResolution.above (by linarith only [hp]) Z.hot)

lemma ReadyFive.reserve (Z:ReadyFive e):10^6*e.Q≤(e.N.toNat:ℝ)*e.price 0*e.layout.s:=by
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have np:0<(e.N:ℝ):=by linarith only [Z.seed.lo,vp]
  have n:0≤e.N:=by exact_mod_cast np.le
  have id:(e.N.toNat:ℝ)=(e.N:ℝ):=by exact_mod_cast Int.toNat_of_nonneg n
  have start:(e.N:ℝ)≤e.layout.s:=by simpa only [Five.layout,id] using Z.physics.age
  have s:e.v≤10^9*e.layout.s:=by linarith only [Z.seed.lo,start]
  have sq:=mul_le_mul Z.seed.lo s vp.le (show 0≤10^9*(e.N:ℝ) by positivity)
  have cost:=mul_le_mul Z.seed.cheap sq (mul_nonneg vp.le vp.le) (show 0≤e.price 0 by linarith only [vp,Z.seed.cheap])
  rw [id,Z.seed.calibrated]
  dsimp only [Shooting.resolution]
  nlinarith only [cost,mul_pos vp (sq_pos_of_pos vp)]

lemma ReadyFive.qscale (Z:ReadyFive e):8*e.Q≤e.H:=by
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have dp:1≤e.d:=by linarith only [Z.cap,Z.seed.large]
  have d:10^100≤e.d:=Z.seed.large.trans Z.cap
  have d2:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^100) d 2
  have three:=pow_le_pow_left₀ vp.le Z.cap 3
  have five:=mul_le_mul_of_nonneg_left (show 8*(10:ℝ)^150≤e.d^2 by linarith only [d2]) (pow_nonneg (zero_le_one.trans dp) 3)
  have coef:=mul_le_mul_of_nonneg_left three (show 0≤8*(10:ℝ)^150 by positivity)
  rw [Z.seed.calibrated]
  dsimp only [Shooting.resolution]
  have top:=pow_le_pow_right₀ dp (show 5≤4+2*e.depth by have:=Z.more;omega)
  nlinarith only [Z.heat,five,coef,top,pow_pos (zero_lt_one.trans_le dp) (4+2*e.depth)]

lemma ReadyFive.before (Z:ReadyFive e) (t:Fin (ExpandedClock.horizon e.b e.K e.P e.J)):
    e.day t<e.layout.stop:=by
  have t':t.val<e.layout.f e.layout.C:=by rw [show e.layout.f e.layout.C=_ from Dates.endDate e.b e.K e.P e.J Z.seed.pp Z.seed.jp];exact t.isLt
  apply live t' e.depth
  intro j h
  have qp:0<e.price j:=by have l:=Z.physics.sched j h;change 1000≤e.price j ∧ _ at l;linarith only [l.1]
  exact Nat.ceil_pos.mpr (by positivity)

lemma ReadyFive.fit_target (Z:ReadyFive e) (x:e.X) (p:Pivot e.K e.P e.J):
    let a:=sourceAddress e.b p
    let A:=e.family.A x
    |e.target x p|≤1/e.Q ∧ ((e.model x).weight p≤1/4→0≤e.target x p) ∧
      compose (fun j=>(A.u j).unit (A.k j)) (shift A.C A.f A.J A.D A.w A.u A.k a.1)
        (e.target x p) e.depth+e.family.error x (e.day a.1) (e.axis a.2)=odds ((e.model x).weight p)/e.B:=by
  intro a A
  have Z':=Z.bounded
  have F:=Z'.feasible x
  have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
  have late:e.layout.f 0≤a.1:=by rw [show e.layout.f 0=e.b+1 from Dates.origin ..];exact SeparableLogisticPairExtension.Family.pivots_late e.b p
  have time:a.1.val<e.layout.f e.layout.C:=by rw [show e.layout.f e.layout.C=_ from Dates.endDate e.b e.K e.P e.J Z.seed.pp Z.seed.jp];exact a.1.isLt
  have w:=Model.all_weights (tuned Z.seed.scales (e.core x)) p
  have q:1/e.H≤1/e.Q:=one_div_le_one_div_of_le qp (by linarith only [Z.qscale,qp])
  exact F.seed_target late time qp (fun _=>by change 10^6*e.Q≤(e.N.toNat:ℝ)*e.price 0*(e.layout.s+(0:ℕ));simpa using Z.reserve) Z'.Hpos Z.hot
    ⟨q.trans ((unit_weight Z.seed.scales (e.core x)).trans w.1),w.2⟩ Z.qscale (Z'.budget x (Z.before a.1).le _)

lemma ReadyFive.fixed (Z:ReadyFive e):∃x:e.X,joint e.family e.root x=x.val:=by
  have R:=Z.seed.scales
  have Z':=Z.bounded
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have qp:1≤e.Q:=by linarith only [R.large]
  have heat:ThermalResolution.heat e.Q≤e.B:=by
    apply le_trans _ Z.hot
    have qh:e.Q≤e.H:=by linarith only [Z.qscale,qp]
    have lg:=Real.log_le_log (zero_lt_one.trans_le qp) qh
    apply mul_le_mul qh _ _ (zero_le_one.trans (qp.trans qh))
    · linarith only [lg]
    · linarith only [Real.log_nonneg qp]
  have box(x:e.X):e.root x∈Set.Icc e.layout.low e.layout.high:=by
    apply target_box R heat Z.seed.len _ _ (fun p=>(Z.fit_target x p).1)
    intro k s j side
    have win:=tuned R (e.core x)
    exact (Z.fit_target x (.aux k s j side)).2.1 ((Model.aux_weight win k s j side).2.trans (by linarith only [win.bk,win.ku]))
  have ord:e.layout.low≤e.layout.high:=by
    have n:=R.time.noise.le
    have p:0≤1/e.Q:=(one_div_pos.mpr (zero_lt_one.trans_le qp)).le
    intro i
    rcases i with i|p'
    · fin_cases i <;> norm_num [Five.layout,low,high]
    · cases p' <;> dsimp [Five.layout,low,high] <;> linarith
  have W:=physicalContinuous R.core R.time R.size vp R.separated (t:=1/e.Q) («J»:=e.J)
  have tgt(p:Pivot e.K e.P e.J):Continuous (fun x:e.X=>e.target x p):=by
    let a:=sourceAddress e.b p
    have weights:Continuous (fun x:e.X=>(e.model x).weight p):=(weight_cont W p).comp e.core_cont
    have cc:=Nine.oddsC weights (fun x=>by
      have v:=Model.all_weights (tuned R (e.core x)) p
      exact ⟨(one_div_pos.mpr (pow_pos vp 4)).trans_le ((min_weight R (e.core x)).trans v.1),v.2.trans_lt (by norm_num)⟩)
    exact (((cc.div_const e.B).sub (Z'.error_cont (e.day a.1) (e.axis a.2))).sub (Z'.regular.drift a.1 e.depth)).div
      (Z'.regular.product e.depth) (fun x=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) (Z'.feasible x).retention.1).ne')
  apply Z'.fixed e.root ord box
  rintro (i|p)
  · exact (feedback_cont (B:=e.B) (burn:=e.b) R (.inl i)).comp e.core_cont
  · cases p with
    | aux k s j b=>exact tgt _
    | joint k b=>cases b <;> exact tgt _
    | core k a=>
      have kk:=W.kx.comp e.core_cont
      have slopeC:Continuous (fun x:e.X=>slope e.N (e.core x)):=by
        have s:=(W.b.div W.kx (fun x=>(W.kp x).ne')).comp e.core_cont
        convert s using 1
        funext x
        exact (mul_div_cancel_left₀ _ (W.kp (e.core x)).ne').symm
      exact ((tgt _).sub ((correction_cont W k a).comp e.core_cont)).div (continuous_const.sub (kk.mul (slopeC.pow 2)))
        (fun x=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (slope_room R (e.core x)).2).ne')

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting SeparableLogisticMixedBurn
open SeparableLogisticBoxInverse (odds)
noncomputable section
set_option exponentiation.threshold 1024
variable {e:Five} {x:e.X}

structure Ignition (e:Five):Prop where
  odd:Odd e.N
  done:terminal e.N (Startup.integerState e.N e.b)
  live:∀j<e.b,Good e.N (Startup.integerState e.N j) ∧ ¬terminal e.N (Startup.integerState e.N j)

structure Run (e:Five) (x:e.X):Prop where
  ready:ReadyFive e
  fixed:joint e.family e.root x=x.val
  aligned:Aligned (e.core x) e.δ e.r e.B e.N e.b
  pivots:∀p,prescribed e.δ e.r e.v e.N (e.core x) p=e.target x p

lemma ReadyFive.create (Z:ReadyFive e) (burn:Ignition e):∃x:e.X,Run e x:=by
  obtain ⟨x,fix⟩:=Z.fixed
  have found:=atFix Z.seed.scales (e.target x) (show e.root x=(e.core x).val from funext fun i=>congrFun fix (.inl i))
  have n:100000≤e.N:=by
    have r:(100000:ℝ)≤(e.N:ℝ):=by linarith only [Z.seed.large,Z.seed.lo]
    exact_mod_cast r
  exact ⟨x,Z,fix,⟨Z.seed.scales,found.1,n,burn.odd,burn.done,burn.live,Z.seed.kp,Z.seed.pp⟩,found.2⟩

lemma Run.origin (A:Run e x):0<e.layout.f 0 ∧ cumulative (e.family.w x) (e.layout.f 0)=e.layout.s:=by
  have eq:e.layout.f 0=e.b+1:=Dates.origin ..
  rw [eq]
  exact ⟨by omega,(baseMass (e.model x) ..).trans (terminalMass _ _ (by linarith only [A.aligned.integers]) A.aligned.live A.aligned.end')⟩

lemma Run.baseRead  (A:Run e x) (t:ℕ):
    orbit (e.family.G x) (e.family.w x) t=readout e.δ e.r e.N e.v (e.core x) ((e.model x).coefficients e.N e.b t):=by
  let f:=projected e.δ e.r (e.core x)
  have R:=A.ready.seed.scales
  have bx:=(gateFit (e.core x) R.time.noise.le).core
  have f₁:0≤f.m:=R.core.pos.le.trans (R.core.bounds bx.1 bx.2.1).1.m_range.1
  have f₂:0≤f.s:=by
    have o:=(R.core.bounds bx.1 bx.2.1).2.1
    change 46/100≤f.s*((e.N:ℝ)/2) at o
    exact (pos_of_mul_pos_left (by linarith only [o]:0<f.s*((e.N:ℝ)/2)) (by linarith only [R.size])).le
  have W:=tuned R (e.core x)
  have gain:=(physicalPrice R.core R.size R.separated R.time.noise.le (e.core x)).2.2.2.2
  induction t with
  | zero=>funext i;fin_cases i <;> simp [orbit,Model.coefficients,readout,FiveGram.score,FiveGram.coreReads,FiveGram.meanRaw,FiveGram.fastRaw]
  | succ t ih=>
    rw [orbit,ih]
    exact (funext fun i=>FiveGram.increments W.kp (W.ku.trans_lt (by norm_num)) gain f₁ f₂
      ((e.model x).coefficients e.N e.b t) (e.family.w x t) i).symm


lemma Run.seed_contact (A:Run e x) (p:Pivot e.K e.P e.J):
    let a:=sourceAddress e.b p
    e.family.raw x (e.day a.1) (e.axis a.2)+e.family.error x (e.day a.1) (e.axis a.2)=odds ((e.model x).weight p)/e.B:=by
  intro a
  let T:=e.family.A x
  have live:a.1.val<e.layout.f e.layout.C:=by rw [show e.layout.f e.layout.C=_ from Dates.endDate e.b e.K e.P e.J A.ready.seed.pp A.ready.seed.jp];exact a.1.isLt
  have F:=A.ready.bounded.feasible x
  have re:=replay T.D T.w T.u T.k (e.family.G x) a.2 live e.depth F.len (stages A.ready.bounded A.fixed A.origin.1 A.origin.2)
  have old:orbit (e.family.G x) T.w (a.1:ℕ) a.2=e.target x p:=by
    rw [show orbit (e.family.G x) T.w (a.1:ℕ)=_ from A.baseRead a.1]
    exact (A.aligned.raw_pivot p).trans (A.pivots p)
  rw [old] at re
  change orbit _ _ _ _+_=_
  exact (congrArg (fun z=>z+e.family.error x (e.day a.1) (e.axis a.2)) re).trans (A.ready.fit_target x p).2.2

lemma Run.sharp_supply {x:e.X} (A:Run e x) (depth:0<e.depth) {t:ℕ}
    (tc:t<e.layout.f e.layout.C):∃i,1/e.d^2≤e.family.w x t i:=by
  let Z:=A.ready.seed
  have live:t<ExpandedClock.horizon e.b e.K e.P e.J:=by rwa [←show e.layout.f e.layout.C=_ from Dates.endDate e.b e.K e.P e.J Z.pp Z.jp]
  obtain ⟨i,hit⟩:=activeMark (e.model x) e.N e.b ⟨t,live⟩
  refine ⟨i,?_⟩
  change 1/e.d^2≤(e.model x).amount ((e.model x).calendarMark e.N e.b t i)
  have two:2≤e.d:=by linarith only [Z.large,A.ready.cap]
  have half:1/e.d^2≤(1:ℝ)/2:=one_div_le_one_div_of_le (by norm_num) (by nlinarith only [two, sq_nonneg (e.d-1)])
  rcases hit with s|⟨p,s⟩|s
  · rw [show (e.model x).calendarMark e.N e.b t i=.half from s];exact half
  · rw [show (e.model x).calendarMark e.N e.b t i=.gate p from s]
    exact (A.ready.sharp_floor depth x).trans (Model.all_weights (tuned Z.scales (e.core x)) p).1
  · rw [show (e.model x).calendarMark e.N e.b t i=.sat true from s];exact half.trans (by norm_num [Model.amount])

lemma Run.extra (A:Run e x) {t:ℕ} (live:t<e.layout.stop) (i:Fin (countRows 5 e.depth)) (added:i.val<2*e.depth):
    e.family.agree x t i:=extra_agree A.ready.bounded A.fixed A.origin.1 A.origin.2
      (fun _ h=>A.sharp_supply A.ready.more h) live i added

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
