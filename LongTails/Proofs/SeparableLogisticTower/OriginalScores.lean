import LongTails.Proofs.SeparableLogisticTower.Initialization
import LongTails.Proofs.SeparableLogisticNestedLifts.Original

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {e:Five} {x:e.X}
lemma Run.native (A:Run e x) {t:ℕ} (live:t<e.layout.f e.layout.C) (i:Fin 5):
    e.family.raw x (e.day t) (e.axis i)=multiplier (e.family.A x) e.depth *
      readout e.δ e.r e.N e.v (e.core x) ((e.model x).coefficients e.N e.b t) i+drift (e.family.A x) t e.depth:=by
  let T:=e.family.A x
  have F:=A.ready.bounded.feasible x
  have h:=replay T.D T.w T.u T.k (e.family.G x) i live e.depth F.len (stages A.ready.bounded A.fixed A.origin.1 A.origin.2)
  rw [compose_affine] at h
  have old:orbit (e.family.G x) T.w t i=_:=congrFun (A.baseRead t) i
  rw [old] at h
  exact h
lemma Run.postRaw (A:Run e x) {t:Fin (horizon e.b e.K e.P e.J)} (late:e.b<t.val)
    (i:Fin 5) (h:Bool) (marking:(e.model x).calendarMark e.N e.b t i=.sat h):
    Model.signedGuard h (2*(1/e.Q)) (readout e.δ e.r e.N e.v (e.core x) ((e.model x).coefficients e.N e.b t) i):=by
  have R:=A.ready.seed.scales
  apply raw_post R _ A.aligned.run A.ready.seed.pp A.aligned.enter t late i h marking
  intro k q
  let p:Pivot e.K e.P e.J:=.core k (.pair (rankRow q) (rankFirst q))
  have price:=A.pivots p
  have fee:=(abs_le.mp (A.ready.fit_target x p).1).1
  rw [←price] at fee
  let w:=e.model x
  have win:=tuned R (e.core x)
  have V:w.b/w.Kx=slope e.N (e.core x):=by
    change (w.Kx*slope e.N (e.core x))/w.Kx=_
    exact mul_div_cancel_left₀ _ win.kp.ne'
  change -(1/e.Q)≤_+(-(w.b/w.Kx)*avg (w.track k (rank (rankRow q) (rankFirst q)) 0)) at fee
  rw [unrank,V] at fee
  dsimp only
  simpa only [factor,Five.model,Shooting.physical,sub_eq_add_neg,neg_mul,w] using fee


lemma singleGuard {s g U a:ℝ} (sp:0≤s) (units:3/4≤U ∧ U≤1)
    (fee:-(s/8)≤a ∧ a≤0) {h:Bool} (base:Model.signedGuard h (2*s) g):
    Model.signedGuard h (s/2) (U*g+a):=by
  have up:0≤U:=by linarith only [units.1]
  cases h
  · change 2*s≤g at base
    change s/2≤_
    nlinarith only [fee.1,base,mul_le_mul_of_nonneg_right units.1 (by linarith only [sp,base]:0≤g),sp]
  · change g≤ -(2*s) at base
    change _≤ -(s/2)
    nlinarith only [fee.2,base,mul_le_mul_of_nonpos_right units.1 (by linarith only [sp,base]:g≤0),sp]

lemma Run.postGuard (A:Run e x) {t:Fin (horizon e.b e.K e.P e.J)} (late:e.b<t.val)
    (i:Fin 5) (h:Bool) (marking:(e.model x).calendarMark e.N e.b t i=.sat h):
    Model.signedGuard h (2/e.H) (e.family.raw x (e.day t) (e.axis i)):=by
  have live:t.val<e.layout.f e.layout.C:=by rw [show e.layout.f e.layout.C=_ from Dates.endDate e.b e.K e.P e.J A.ready.seed.pp A.ready.seed.jp];exact t.isLt
  have first:e.layout.f 0≤t.val:=by rw [show e.layout.f 0=_ from Dates.origin e.b e.P e.J];exact late
  have qp:0<e.Q:=by linarith only [A.ready.seed.scales.large]
  have F:=A.ready.bounded.feasible x
  have fee:=F.seed_drift first live qp (fun _=>by change 10^6*e.Q≤(e.N.toNat:ℝ)*e.price 0*(e.layout.s+(0:ℕ));simpa using A.ready.reserve)
  rw [mul_comm (8:ℝ) e.Q,←div_div] at fee
  have g:=singleGuard (one_div_pos.mpr qp).le F.retention fee (A.postRaw late i h marking)
  have q:=A.ready.qscale
  have small:2/e.H≤(1/e.Q)/2:=by
    rw [div_div];exact (div_le_div_iff₀ (by linarith only [q,qp]) (by positivity)).mpr (by linarith only [q,qp])
  rw [A.native live]
  cases h <;> first | exact small.trans g | exact g.trans (neg_le_neg small)
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section
variable {n:ℕ} {I:Type} {L:Layout I} {V:Family L n}
lemma before {C t:ℕ} {f J:ℕ→ℕ} (ft:t<f 0) (l:ℕ):inherited C f J t l=t:=by
  induction l with
  | zero=>rfl
  | succ l ih=>simp only [inherited,ih,stamp,origin,ite_eq_left ft]

lemma Certified.earlyDebit (Z:Certified V) (x:L.X) {t:ℕ} (tp:0<t) (ft:t<L.f 0)
    (fp:0<L.f 0) (base:cumulative (V.w x) (L.f 0)=L.s) {j:ℕ} (jr:j<L.r):
    let A:=V.A x
    let d:=shift A.C A.f A.J A.D A.w A.u A.k t j;
    -(2/(L.q j*L.s))≤d ∧ d≤0:=by
  intro A d
  let w:=weights L.C L.f L.J A.D (V.w x) j
  have F:=Z.feasible x
  have nn:=F.nonneg jr.le
  have data:=V.launch x fp base j
  rw [origin] at data
  have low:0≤cumulative w t:=monotone_sum w (stop:=L.f 0) (fun k _=>nn k) (Nat.zero_le t) ft.le
  have high:cumulative w t≤L.sj j:=(monotone_sum w (fun k _=>nn k) ft.le le_rfl).trans data.le
  have part:=V.parts x j
  have fee:=Nine.early_shift (Z.layout.hardware x jr) part.1 part.2 low high
  have pp:0<L.q j:=by linarith only [(Z.layout.sched j jr).1]
  have sp:0<L.s:=by linarith only [Z.layout.base]
  have st:L.s≤L.sj j:=by exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have c:2/(L.q j*L.sj j)≤2/(L.q j*L.s):=div_le_div_of_nonneg_left (by norm_num) (mul_pos pp sp) (mul_le_mul_of_nonneg_left st pp.le)
  have date:inherited L.C L.f L.J t j=t:=before ft j
  change -(2/(L.q j*L.s))≤shift L.C L.f L.J A.D A.w A.u A.k t j ∧ shift L.C L.f L.J A.D A.w A.u A.k t j≤0
  simp only [shift,date,oldState,origin,ite_eq_left ft,initial,ite_eq_right tp.ne']
  exact ⟨(neg_le_neg c).trans fee.1,fee.2⟩

lemma totalDebit {r:ℕ} {s:ℝ} (sp:0<s) {q u a:ℕ→ℝ} (q0:0≤q 0) (pp:∀j<r,0<q j)
    (gap:∀j,j+1<r→2*q j≤q (j+1)) (units:∀j<r,u j∈Set.Icc 0 1)
    (fees:∀j<r,-(2/(q j*s))≤a j ∧ a j≤0):
    -(4/(q 0*s))≤compose u a 0 r ∧ compose u a 0 r≤0:=by
  by_cases none:r=0
  · subst r
    exact ⟨neg_nonpos.mpr (div_nonneg (by norm_num) (mul_nonneg q0 sp.le)),le_rfl⟩
  have induct(j:ℕ)(jr:j<r):-(4/(q 0*s))+2/(q j*s)≤compose u a 0 (j+1) ∧ compose u a 0 (j+1)≤0:=by
    induction j with
    | zero=>
      simpa [compose,show -(4/(q 0*s))+2/(q 0*s)= -(2/(q 0*s)) by ring] using fees 0 jr
    | succ j ih=>
      obtain ⟨lo,hi⟩:=ih (by omega)
      obtain ⟨un,uc⟩:=units (j+1) jr
      have f:=fees (j+1) jr
      have p:=pp j (by omega)
      have p':=pp (j+1) jr
      have cap:4/(q (j+1)*s)≤2/(q j*s):=(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right (gap j jr) sp.le])
      rw [compose]
      exact ⟨by nlinarith only [lo,mul_le_mul_of_nonpos_right uc hi,cap,f.1,show 4/(q (j+1)*s)=2*(2/(q (j+1)*s)) by ring],add_nonpos (mul_nonpos_of_nonneg_of_nonpos un hi) f.2⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero none
  have v:=induct j (by omega)
  exact ⟨by linarith only [v.1,div_nonneg (by norm_num:0≤(2:ℝ)) (mul_nonneg (pp j (by omega)).le sp.le)],v.2⟩
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
set_option exponentiation.threshold 1024
variable {e:Five} {x:e.X}
lemma Run.burnDebit (A:Run e x) {t:ℕ} (tp:0<t) (ft:t<e.layout.f 0):
    -(1/(128*e.v^2))≤drift (e.family.A x) t e.depth ∧ drift (e.family.A x) t e.depth≤0:=by
  let Z:=A.ready
  let T:=e.family.A x
  have F:=Z.bounded.feasible x
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have pp:0<e.price 0:=by linarith only [Z.seed.cheap,vp]
  have sp:0<e.layout.s:=by linarith only [Z.physics.base]
  have pos(j:ℕ)(jc:j<e.layout.r):0<e.layout.q j:=by linarith only [(Z.physics.sched j jc).1]
  have gap(j:ℕ)(jc:j+1<e.layout.r):2*e.layout.q j≤e.layout.q (j+1):=by linarith only [Z.physics.sep j jc,pos j (by omega)]
  have unit(j:ℕ)(jc:j<e.layout.r):(T.u j).unit (T.k j)∈Set.Icc (0:ℝ) 1:=by
    obtain ⟨a,b⟩:=(F.cells j jc).rates.2.2.2.2.2.2.2.2.2
    exact ⟨(by norm_num : (0:ℝ)≤3/4).trans a,b⟩
  have s:=totalDebit sp (q:=e.layout.q) pp.le pos gap unit (fun j jr=>Z.bounded.earlyDebit x tp ft A.origin.1 A.origin.2 jr)
  have np:0<(e.N:ℝ):=by linarith only [Z.seed.lo,vp]
  have ni:0≤e.N:=by exact_mod_cast np.le
  have id:(e.N.toNat:ℝ)=(e.N:ℝ):=by exact_mod_cast Int.toNat_of_nonneg ni
  have age:(e.N:ℝ)≤e.layout.s:=by simpa only [Five.layout,id] using Z.physics.age
  have vs:e.v≤10^9*e.layout.s:=by linarith only [age,Z.seed.lo]
  have sq:=mul_le_mul_of_nonneg_right vs vp.le
  have prod:=mul_le_mul_of_nonneg_right Z.seed.cheap sp.le
  have cost:4/(e.price 0*e.layout.s)≤1/(128*e.v^2):=(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [sq,prod,sq_pos_of_pos vp])
  exact ⟨(neg_le_neg cost).trans s.1,s.2⟩
lemma Run.burnGuard (A:Run e x) {j:ℕ} (early:j<e.b) (i:Fin 5) (h:Bool)
    (marking:(e.model x).calendarMark e.N e.b (j+1) i=.sat h):
    Model.signedGuard h (2/e.H) (e.family.raw x (e.day (j+1)) (e.axis i)):=by
  have Z:=A.ready
  have fp:e.layout.f 0=e.b+1:=Dates.origin ..
  have live:j+1<e.layout.f e.layout.C:=lt_of_lt_of_le (by omega:j+1<e.layout.f 0) (Z.physics.order.monotone (Nat.zero_le _))
  let w:=e.model x
  let g:=readout e.δ e.r e.N e.v (e.core x) (w.coefficients e.N e.b (j+1)) i
  let m:ℝ:=ModularRead.M e.N
  let d:=w.b/(32*m)
  have fee:=burn_bias Z.seed.scales (e.core x)
  have mp:0<m:=by dsimp only [m];exact_mod_cast (ModularRead.factorBounds (by linarith only [A.aligned.integers]:100≤e.N)).1
  have dl:1/(8*e.v^2)≤d:=by
    change 4/e.v^2*m≤w.b at fee
    apply (le_div_iff₀ (by positivity:0<32*m)).mpr
    convert fee using 1;ring
  have gain:=A.aligned.raw_burn early i
  have step:=burn_dose w e.N early i
  rw [marking] at step
  change (if ModularRead.stepWeights e.N (ModularRead.excess e.N j) (Startup.integerState e.N j) i=1 then g≤ -d else d≤g) at gain
  rw [←step] at gain
  have base:Model.signedGuard h (2*(1/(16*e.v^2))) g:=by
    cases h <;> norm_num [Model.amount] at gain <;> dsimp [Model.signedGuard] <;> linarith only [gain,dl,show 2*(1/(16*e.v^2))=1/(8*e.v^2) by ring]

  have F:=Z.bounded.feasible x
  have shifts:=A.burnDebit (Nat.zero_lt_succ j) (show j+1<e.layout.f 0 by omega)
  rw [show 128*e.v^2=16*e.v^2*8 by ring,←div_div] at shifts
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have top:10^6≤e.d:=Z.physics.price
  have dp:1≤e.d:=by linarith only [top]
  have cap':64≤e.d:=by linarith only [top]
  have sq:=pow_le_pow_left₀ vp.le Z.cap 2
  have capH:64*e.v^2≤e.H:=by
    have g:=mul_le_mul cap' sq (sq_nonneg e.v) (zero_le_one.trans dp)
    have m:=pow_le_pow_right₀ dp (show 3≤4+2*e.depth by omega)
    nlinarith only [g,m,Z.heat,pow_pos (zero_lt_one.trans_le dp) (4+2*e.depth)]
  have small:2/e.H≤(1/(16*e.v^2))/2:=by rw [div_div];exact (div_le_div_iff₀ (by linarith only [capH,sq_pos_of_pos vp]) (by positivity)).mpr (by nlinarith only [capH])
  have good:=singleGuard (by positivity) F.retention shifts base
  rw [A.native live]
  cases h <;> first | exact small.trans good | exact good.trans (neg_le_neg small)
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
