import LongTails.Proofs.SeparableLogisticNestedLifts.Inactive
import LongTails.Proofs.SeparableLogisticNestedLifts.Chronology
import LongTails.Proofs.SeparableLogisticNestedLifts.Matched

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock ExpandedClock
open SeparableLogisticBoxInverse (odds)
noncomputable section

lemma transferGuard {s g U V a b:ℝ} (sp:0≤s) (units:3/4≤U ∧ 3/4≤V ∧ V≤1)
    (one:-(s/8)≤a ∧ a≤0) (two:-(s/8)≤b ∧ b≤0) {h:Bool} (base:Model.signedGuard h (2*s) g):
    Model.signedGuard h (s/2) (V*(U*g+a)+b):=by
  have up:0≤U:=by linarith only [units.1]
  have vp:0≤V:=by linarith only [units.2.1]
  have product:9/16≤V*U:=by nlinarith only [mul_le_mul units.2.1 units.1 (by norm_num:(0:ℝ)≤3/4) vp]
  have cb:-(s/8)≤V*a:=by linarith only [mul_le_mul_of_nonneg_left one.1 vp,mul_le_mul_of_nonneg_right units.2.2 (div_nonneg sp (by norm_num:(0:ℝ)≤8)),show V*(-(s/8))= -(V*(s/8)) by ring]
  cases h
  · change 2*s≤g at base
    change s/2≤_
    have g0:0≤g:=by linarith only [sp,base]
    nlinarith only [base,mul_le_mul_of_nonneg_right product g0,cb,two.1,sp]
  · change g≤ -(2*s) at base
    change _≤ -(s/2)
    have g0:g≤0:=by linarith only [sp,base]
    nlinarith only [base,mul_le_mul_of_nonpos_right product g0,mul_nonpos_of_nonneg_of_nonpos vp one.2,two.2,sp]

variable {e:Env} {x:e.X}
lemma Matched.native {t:ℕ} (A:Matched e x) (live:t<e.f e.C) (i:Fin 5):
    let U:=(e.U x).unit (e.k x)
    let V:=(e.V x).unit (e.l x)
    let g:=readout e.δ e.r e.N e.v (e.core x) ((e.W x).coefficients e.N e.burn t) i
    orbit (e.A₉ x) (e.nine x) (e.finalDate t) i.succ.succ.succ.succ=
      V*(U*g+e.shift₁ x t)+e.shift₂ x t:=by
  intro U V g
  have one:=(A.inner.stamped (e.A₅ x) live).1
  have lp:0<e.L:=A.data.seed.lp
  have mid:e.middleDate t<e.F e.C₂:=by rw [show e.F e.C₂=edge e.f (2*e.L) e.C from boundary _ _ _ (by omega)];exact (stamp_bounds _ live).2
  have two:=(A.outer.stamped (e.A₇ x) mid).1
  change orbit (e.A₉ x) (e.nine x) (e.finalDate t)=full (e.V x) (e.l x) (e.z₂ x t) (orbit (e.A₇ x) (e.seven x) (e.middleDate t)) at two
  change orbit (e.A₇ x) (e.seven x) (e.middleDate t)=full (e.U x) (e.k x) (e.z₁ x t) (orbit (e.A₅ x) (e.source x) t) at one
  rw [two,one,A.baseRead];rfl

lemma Matched.postRaw (A:Matched e x) {t:Fin (horizon e.burn e.K e.P e.J)} (late:e.burn<t.val)
    (i:Fin 5) (h:Bool) (marking:(e.W x).calendarMark e.N e.burn t i=.sat h):
    Model.signedGuard h (2*(1/e.Q)) (readout e.δ e.r e.N e.v (e.core x) ((e.W x).coefficients e.N e.burn t) i):=by
  have R:=A.data.seed.scales
  apply raw_post R _ A.aligned.run A.data.seed.pp A.aligned.enter t late i h marking
  intro k q
  let p:Pivot e.K e.P e.J:=.core k (.pair (rankRow q) (rankFirst q))
  have price:=A.seed p
  have fee:=(abs_le.mp (A.data.oldInverse x p).1).1
  rw [←price] at fee
  let w:=e.W x
  have win:=tuned R (e.core x)
  have V:w.b/w.Kx=slope e.N (e.core x):=by
    change (w.Kx*slope e.N (e.core x))/w.Kx=_
    exact mul_div_cancel_left₀ _ win.kp.ne'
  change -(1/e.Q)≤_+(-(w.b/w.Kx)*avg (w.track k (rank (rankRow q) (rankFirst q)) 0)) at fee
  rw [unrank,V] at fee
  dsimp only
  simpa only [factor,Env.W,Shooting.physical,sub_eq_add_neg,neg_mul,w] using fee

lemma Data.qheat (Z:Data e):8*e.Q≤e.d^20:=by
  have v:0<e.v:=by linarith only [Z.seed.large]
  have d:1≤e.d:=by linarith only [Z.size.2.2.2.2.1]
  have vd:e.v≤e.d:=by nlinarith only [Z.small,Z.large,v]
  have w:=mul_le_mul (show (8:ℝ)*10^150≤e.d by nlinarith only [Z.small,Z.large,Z.seed.large])
    (pow_le_pow_left₀ v.le vd 3) (pow_nonneg v.le _) (zero_le_one.trans d)
  rw [Z.seed.calibrated];dsimp only [Shooting.resolution]
  nlinarith only [w,pow_le_pow_right₀ d (show 4≤20 by decide)]

lemma Matched.postGuard (A:Matched e x) {t:Fin (horizon e.burn e.K e.P e.J)} (late:e.burn<t.val)
    (i:Fin 5) (h:Bool) (marking:(e.W x).calendarMark e.N e.burn t i=.sat h):
    Model.signedGuard h (2/e.d^20) (orbit (e.A₉ x) (e.nine x) (e.finalDate t) i.succ.succ.succ.succ):=by
  have Z:=A.data
  have live:t.val<e.f e.C:=by rw [show e.f e.C=_ from Dates.endDate e.burn e.K e.P e.J Z.seed.pp Z.seed.jp];exact t.isLt
  have late':e.f 0≤t.val:=by rw [show e.f 0=_ from Dates.origin e.burn e.P e.J];exact late
  have sh:=Z.shifts x late' live
  have ⟨H,F⟩:=Z.fees x
  have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
  have qheat:=Z.qheat
  have small:2/e.d^20≤(1/e.Q)/2:=by
    rw [div_div];exact (div_le_div_iff₀ (by linarith only [qheat,qp]) (by positivity)).mpr (by linarith only [qheat,qp])
  have cost: -(1/e.Q/8)≤ -(1/(16*e.Q)):=by
    rw [div_div];exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith only [qp]))
  have g:=transferGuard (one_div_pos.mpr qp).le
    ⟨H.rates.2.2.2.2.2.2.2.2.2.1,F.rates.2.2.2.2.2.2.2.2.2⟩
    ⟨cost.trans sh.1.1,sh.1.2⟩ ⟨cost.trans sh.2.1,sh.2.2⟩ (A.postRaw late i h marking)
  rw [A.native live]
  cases h <;> first | exact small.trans g | exact g.trans (neg_le_neg small)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
noncomputable section

lemma early_shift {D:Schedule} {U:Tilt} {k S P B:ℝ} (H:Hardware U k S P)
    (p:D.plus=k*U.plus) (m:D.minus=k*U.minus) (lo:0≤B) (hi:B≤S) :
    let z:Scores:=⟨k-D.plus*B,k-D.minus*B⟩;
    -(2/(P*S))≤U.correction k z.p z.m ∧ U.correction k z.p z.m≤0:=by
  intro z
  obtain ⟨kp,ku,up,um,mean,_⟩:=H.rates
  have sp:0<S:=by linarith only [H.start]
  have pp:0<P:=by linarith only [H.price]
  have xu {a:ℝ} (nn:0≤a) (cap:a≤1/S):0≤k-k*a*B ∧ k-k*a*B≤k:=by
    have one:=mul_le_mul cap hi lo (one_div_pos.mpr sp).le
    rw [one_div_mul_cancel sp.ne'] at one
    have v:=mul_le_mul_of_nonneg_left one kp.le
    exact ⟨by nlinarith only [v],by linarith only [mul_nonneg (mul_nonneg kp.le nn) lo]⟩
  have a:=xu up.le H.plus.2
  have b:=xu um.le H.minus.2
  have raw:=U.cold up.le um.le kp (ku.trans (by norm_num)) a.1 b.1 a.2 b.2
  have cheap:k≤2/P:=H.fee.2.trans ((div_le_div_iff₀ (by positivity) pp).mpr (by linarith only [pp]))
  have bound:=mul_le_mul mean cheap kp.le (one_div_pos.mpr sp).le
  dsimp only [z];rw [p,m]
  exact ⟨by linarith only [raw.1,bound,show 1/S*(2/P)=2/(P*S) by ring],raw.2⟩

variable {e:Env} {x:e.X}
lemma Matched.burnShifts (A:Matched e x) {t:ℕ} (start:0<t) (early:t≤e.burn):
    (-(1/(128*e.v^2))≤e.shift₁ x t ∧ e.shift₁ x t≤0) ∧
    (-(1/(128*e.v^2))≤e.shift₂ x t ∧ e.shift₂ x t≤0):=by
  have Z:=A.data
  have ⟨H,F⟩:=Z.fees x
  have f₀:e.f 0=e.burn+1:=Dates.origin ..
  have F₀:e.F 0=e.f 0:=by simp [Env.F,StackClock.next]
  have ft:t<e.f 0:=by omega
  have T:t<e.F 0:=by omega
  have mid:e.middleDate t=t:=ite_eq_left ft
  have M:cumulative (e.source x) (e.f 0)=e.S:=by
    rw [f₀];exact (baseMass (e.W x) ..).trans (terminalMass _ _ (by linarith only [Z.integer]) A.aligned.live A.aligned.end')
  have M':cumulative (e.seven x) (e.f 0)=e.S+1:=by
    rw [show cumulative (e.seven x) (e.f 0)=cumulative (e.source x) (e.f 0)+1 from StackClock.launch (e.D x) _ (by omega) le_rfl,M]
  have nn:=Z.positive x
  have x₁:=monotone_sum (e.source x) (stop:=e.f 0) (fun j _=>nn.1 j) (Nat.zero_le t) ft.le
  have x₂:=monotone_sum (e.seven x) (stop:=e.f 0) (fun j _=>nn.2 j) (Nat.zero_le t) ft.le
  have y₁:=monotone_sum (e.source x) (stop:=e.f 0) (fun j _=>nn.1 j) ft.le le_rfl
  have y₂:=monotone_sum (e.seven x) (stop:=e.f 0) (fun j _=>nn.2 j) ft.le le_rfl
  rw [M] at y₁;rw [M'] at y₂
  have a:=early_shift H (D:=e.D x) rfl rfl (show 0≤cumulative (e.source x) t from x₁) y₁
  have b:=early_shift F (D:=e.G x) rfl rfl (show 0≤cumulative (e.seven x) t from x₂) y₂
  have word:e.v≤10^9*e.S:=by
    have n:=Z.integer
    have cast:(e.N.toNat:ℝ)=(e.N:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg (by omega:0≤e.N))
    have age:=Z.size.2.1;rw [cast] at age
    nlinarith only [Z.seed.lo,age]
  have cp:0<e.c:=by linarith only [H.price]
  have dp:0<e.d:=by linarith only [F.price]
  have sp:0<e.S:=by linarith only [H.start]
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have room:256*e.v^2≤e.c*e.S:=by
    rw [Z.small];nlinarith only [mul_le_mul_of_nonneg_left word vp.le,mul_pos vp sp]
  have more:=mul_le_mul (show e.c≤e.d by nlinarith only [Z.large,cp]) (show e.S≤e.S+1 by linarith) sp.le dp.le
  have p₁:2/(e.c*e.S)≤1/(128*e.v^2):=(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [room])
  have p₂:2/(e.d*(e.S+1))≤1/(128*e.v^2):=(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [room,more])
  simp only [Env.shift₁,Env.shift₂,Env.z₁,Env.z₂,mid,oldState,ite_eq_left ft,ite_eq_left T,initial,ite_eq_right start.ne']
  exact ⟨⟨(neg_le_neg p₁).trans a.1,a.2⟩,⟨(neg_le_neg p₂).trans b.1,b.2⟩⟩

lemma Matched.burnGuard (A:Matched e x) {j:ℕ} (early:j<e.burn) (i:Fin 5) (h:Bool)
    (marking:(e.W x).calendarMark e.N e.burn (j+1) i=.sat h):
    Model.signedGuard h (2/e.d^20) (orbit (e.A₉ x) (e.nine x) (e.finalDate (j+1)) i.succ.succ.succ.succ):=by
  have Z:=A.data
  have fp:e.f 0=e.burn+1:=Dates.origin ..
  have live:j+1<e.f e.C:=lt_of_lt_of_le (by omega:j+1<e.f 0) (Z.order.1.monotone (Nat.zero_le _))
  let w:=e.W x
  let g:=readout e.δ e.r e.N e.v (e.core x) (w.coefficients e.N e.burn (j+1)) i
  let m:ℝ:=ModularRead.M e.N
  let d:=w.b/(32*m)
  have fee:=burn_bias Z.seed.scales (e.core x)
  have mp:0<m:=by dsimp only [m];exact_mod_cast (ModularRead.factorBounds (by linarith only [Z.integer]:100≤e.N)).1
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
  have ⟨H,F⟩:=Z.fees x
  have shifts:=A.burnShifts (Nat.zero_lt_succ j) early
  rw [show 128*e.v^2=16*e.v^2*8 by ring,←div_div] at shifts
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have dp:1≤e.d:=by linarith only [F.price]
  have vd:8*e.v≤e.d:=by nlinarith only [Z.small,Z.large,vp]
  have room:64*e.v^2≤e.d^20:=by nlinarith only [pow_le_pow_left₀ (by positivity:0≤8*e.v) vd 2,pow_le_pow_right₀ dp (show 2≤20 by decide)]
  have cap:2/e.d^20≤1/(16*e.v^2)/2:=by rw [div_div];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr;nlinarith only [room]
  have result:=transferGuard (by positivity) ⟨H.rates.2.2.2.2.2.2.2.2.2.1,F.rates.2.2.2.2.2.2.2.2.2⟩ shifts.1 shifts.2 base
  rw [A.native live]
  cases h <;> first | exact cap.trans result | exact result.trans (neg_le_neg cap)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
open SeparableLogisticBoxInverse (odds)
noncomputable section

lemma zone_at {f:ℕ→ℕ} {C K L a i:ℕ} (ac:a<C*K) (kp:0<K) (ic:i≤L):
    let t:=edge (StackClock.next f K) L a+i
    ∃h<C,blockStart f K L h≤t ∧ t<blockStop f K L h:=by
  intro t
  let h:=a/K
  let r:=a%K
  have hc:h<C:=(Nat.div_lt_iff_lt_mul kp).mpr ac
  have rc:r<K:=Nat.mod_lt a kp
  have eq:h*K+r=a:=Nat.div_add_mod' a K
  have base:=lifted_block (f:=f) (h:=h) (L:=L) rc
  rw [eq] at base
  have top:=Nat.mul_le_mul_right (L+1) rc
  rw [Nat.succ_mul] at top
  exact ⟨h,hc,by dsimp only [t];omega,by dsimp only [blockStop,t];omega⟩

lemma Data.zones {e:Env} (Z:Data e):
    let belongs:=fun t=>∃h<e.C,blockStart e.f (2*e.L) (2*e.M) h≤t ∧ t<blockStop e.f (2*e.L) (2*e.M) h
    (∀h<e.C,∀j<e.L,∀b,belongs (innerDate e h j b)) ∧ (∀h<e.C₂,∀j b,belongs (outerDate e h j b)):=by
  intro belongs
  have lp:0<e.L:=Z.seed.lp
  have kp:0<2*e.L:=by omega
  constructor
  · intro h hc j jc b
    have h':=Nat.mul_le_mul_right (2*e.L) hc
    rw [Nat.succ_mul] at h'
    have fit:address e h j b<e.C₂:=by
      have i':=(digitOf_spec jc b).1
      dsimp only [address,Env.C₂];omega
    exact zone_at (show e.C₂-1-address e h j b<e.C₂ by omega) kp (le_refl (2*e.M))
  · intro h hc j b
    exact zone_at (show e.C₂-1-h<e.C₂ by omega) kp (show 2*e.M-1-digitOf j b≤2*e.M by omega)

lemma auxMarks {K P J:ℕ} (w:Model K P J) (N:ℤ) (burn:ℕ) (t:Fin (ExpandedClock.horizon burn K P J))
    {k s j b} (visit:ExpandedClock.visitAt N burn t=.aux k s j b) (i:Fin 5):
    w.calendarMark N burn t i=.sat false ∨ w.calendarMark N burn t i=.gate (.aux k s j b):=by
  simp only [Model.calendarMark,dite_eq_left t.isLt,visit]
  cases b <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma gateAddress {K P J:ℕ} (w:Model K P J) (N:ℤ) (burn:ℕ) (t:Fin (ExpandedClock.horizon burn K P J))
    (i:Fin 5) (p:Pivot K P J) (mark:w.calendarMark N burn t i=.gate p):sourceAddress burn p=(t,i):=
  ExpandedClock.inverseAddress burn N (ModularRead.excess N (t.val-1)) t i p
    (by simpa only [Model.calendarMark,dite_eq_left t.isLt] using mark)

variable {e:Env} {x:e.X}
lemma Matched.anchor (A:Matched e x) {h:ℕ} (hc:h<e.C) (i:Fin 5):
    -(1/e.d^20)≤e.raw x (e.finalDate (e.f h)) i.succ.succ.succ.succ:=by
  have Z:=A.data
  obtain ⟨t,k,s,j,b,eq,visit⟩:=Dates.active e.N e.burn h hc Z.seed.pp Z.seed.jp
  change t.val=e.f h at eq
  have kind:(e.W x).calendarMark e.N e.burn t i=.sat false ∨ (e.W x).calendarMark e.N e.burn t i=.gate (.aux k s j b):=auxMarks (e.W x) _ _ t visit i
  have late:e.burn<t.val:=by
    have fp:e.f 0=e.burn+1:=Dates.origin ..
    have le:=Z.order.1.monotone (Nat.zero_le h);omega
  rw [←eq]
  have dp:0<e.d:=by linarith only [Z.size.2.2.2.2.1]
  rcases kind with no|yes
  · have g:=A.postGuard late i false no
    change 2/e.d^20≤_ at g
    exact ((neg_nonpos.mpr (one_div_pos.mpr (pow_pos dp _)).le).trans (div_nonneg (by norm_num) (pow_nonneg dp.le _))).trans g
  · let p:=Pivot.aux k s j b
    have loc:=gateAddress (e.W x) _ _ t i p yes
    have at':=A.baseContact p
    dsimp only at at';erw [loc] at at'
    have w:=Model.all_weights (tuned Z.seed.scales (e.core x)) p
    have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
    have lo:=one_div_le_one_div_of_le qp (show e.Q≤e.d^20 by linarith only [Z.qheat,qp])
    have live:t.val<e.f e.C:=eq ▸ Z.order.1 hc
    have haveT:=(Z.times (by rw [show e.f 0=e.burn+1 from Dates.origin ..];exact late) live).2.2
    have fine:=ThermalResolution.inverse (by linarith only [Z.qheat,Z.seed.scales.large]:4≤e.d^20) Z.hot
      (lo.trans ((unit_weight Z.seed.scales (e.core x)).trans w.1)) w.2 (Z.ghost x haveT.le i.succ.succ.succ.succ)
    exact (abs_le.mp (by rw [eq_sub_of_add_eq at'];exact fine.1 : |orbit (e.A₉ x) (e.nine x) (e.finalDate t) i.succ.succ.succ.succ|≤1/e.d^20)).1

lemma Matched.zoneGuard (A:Matched e x) {h t:ℕ} (hc:h<e.C) (lo:blockStart e.f (2*e.L) (2*e.M) h≤t)
    (hi:t<blockStop e.f (2*e.L) (2*e.M) h) (i:Fin 5):
    2/e.d^20≤e.raw x t i.succ.succ.succ.succ:=by
  let stop:=blockStop e.f (2*e.L) (2*e.M) h
  let T:=stop-t
  have eq:t+T=stop:=Nat.add_sub_of_le hi.le
  have Z:=A.data
  have kp:0<2*e.L:=by have p:0<e.L:=Z.seed.lp;omega
  have at':e.finalDate (e.f h)=stop:=block_stop Z.order.1 Z.order.2 kp hc
  have sc:stop<e.horizon:=by
    rw [←at'];exact (Z.times (Z.order.1.monotone (Nat.zero_le h)) (Z.order.1 hc)).2.2
  let r:=i.succ.succ.succ.succ
  have floor:=A.anchor hc i
  rw [at',←eq] at floor
  have life(s:ℕ) (st:s<T):t+s<e.horizon:=by omega
  have neg(s:ℕ) (st:s<T) (u:Fin 9) (hot:0<e.nine x (t+s) u):e.A₉ x u r≤ -(1/(8*e.d^2)):=by
    have young:u.val<4:=by
      by_contra! v
      let j:Fin 5:=⟨u.val-4,by have:=u.isLt;omega⟩
      have coord:u=j.succ.succ.succ.succ:=by apply Fin.ext;change u.val=u.val-4+1+1+1+1;omega
      have inactive:=(Z.zone hc x (by omega:blockStart e.f (2*e.L) (2*e.M) h≤t+s)
        (by change t+s<stop;omega) j).1
      rw [coord,inactive] at hot;exact lt_irrefl _ hot
    have ne:r≠u:=by intro z;have y:=congrArg Fin.val z;change i.val+1+1+1+1=u.val at y;omega
    rw [A.symmetry u r];exact Z.angles x u young r ne
  have fund:=Z.funding x t (hi.trans sc)
  obtain ⟨j,cash⟩:=fund.2
  have total:=cash.trans (Finset.single_le_sum (s:=Finset.univ) (f:=e.nine x t) (fun a _=>fund.1 a) (Finset.mem_univ j))
  have dp:0<e.d:=by linarith only [Z.size.2.2.2.2.1]
  have β:0≤1/(8*e.d^2):=by positivity
  have cap:2/e.d^20+1/e.d^20≤1/(8*e.d^2)*(1/e.d^12):=by
    field_simp
    have d:24≤e.d:=by linarith only [Z.size.2.2.2.2.1]
    have g:=d.trans (by simpa using pow_le_pow_right₀ (by linarith only [d]:1≤e.d) (show 1≤6 by decide))
    nlinarith only [g]
  exact accumulated_guard (first:=t) (count:=T) β (fun _ _=>rfl) (fun s st=>(Z.funding x _ (life s st)).1)
    neg floor (s:=0) (by change 0<stop-t;omega) (cap.trans (mul_le_mul_of_nonneg_left total β))

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine
