import LongTails.Proofs.SeparableLogisticNestedLifts.Parameters

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock Envelope
open SeparableLogisticBoxInverse (odds)
noncomputable section
set_option exponentiation.threshold 1024

lemma correction_price {U:Tilt} {k P S Q:ℝ} (H:Hardware U k S P) (qp:0<Q)
    (room:9216*Q≤P*S^2):144*U.mean*strength U k≤1/(16*Q):=by
  have pp:0<P:=by linarith only [H.price]
  have sp:0<S:=by linarith only [H.start]
  obtain ⟨_,_,_,_,mu,low,high,_⟩:=H.rates
  have pos:0≤strength U k:=(by positivity : 0≤1/(2*(P*S))).trans low
  have both:=mul_le_mul mu high pos (show 0≤1/S by positivity)
  have scale:144*((1/S)*(4/(P*S)))≤1/(16*Q):=by
    field_simp
    nlinarith only [room]
  nlinarith only [both,scale]

def Env.middleDate (e:Env) (j:ℕ):=stamp e.f e.C (2*e.L) j
def Env.finalDate (e:Env) (j:ℕ):=stamp e.F e.C₂ (2*e.M) (e.middleDate j)
def Env.z₁ (e:Env) (x:e.X) (j:ℕ):=oldState e.f e.C (e.D x) (e.k x) (e.source x) j
def Env.z₂ (e:Env) (x:e.X) (j:ℕ):=oldState e.F e.C₂ (e.G x) (e.l x) (e.seven x) (e.middleDate j)
def Env.shift₁ (e:Env) (x:e.X) (j:ℕ):=(e.U x).correction (e.k x) (e.z₁ x j).p (e.z₁ x j).m
def Env.shift₂ (e:Env) (x:e.X) (j:ℕ):=(e.V x).correction (e.l x) (e.z₂ x j).p (e.z₂ x j).m

lemma Data.times {e:Env} (Z:Data e) {j:ℕ} (late:e.f 0≤j) (live:j<e.f e.C):
    e.F 0≤e.middleDate j ∧ e.middleDate j<e.F e.C₂ ∧ e.finalDate j<e.horizon:=by
  obtain ⟨lo,hi⟩:=stamp_bounds (2*e.L) live
  have lp:0<e.L:=Z.seed.lp
  have mid:e.F e.C₂=edge e.f (2*e.L) e.C:=boundary _ _ _ (by omega)
  have in₇:e.middleDate j<e.F e.C₂:=by rw [mid];exact hi
  exact ⟨by simpa [Env.F,StackClock.next,Env.middleDate] using late.trans lo,in₇,(stamp_bounds (2*e.M) in₇).2⟩

lemma Data.shifts {e:Env} (Z:Data e) (x:e.X) {j:ℕ} (late:e.f 0≤j) (live:j<e.f e.C):
    (-(1/(16*e.Q))≤e.shift₁ x j ∧ e.shift₁ x j≤0) ∧
    (-(1/(16*e.Q))≤e.shift₂ x j ∧ e.shift₂ x j≤0):=by
  obtain ⟨H,F⟩:=Z.fees x
  have ⟨k,ku,up,um,_⟩:=H.rates
  have ⟨l,lu,vp,vm,_⟩:=F.rates
  have bounds:=Z.both x
  have times:=Z.times late live
  have rates:=Z.ledger x
  have nn:=Z.positive x
  have one:=laterCorrection bounds.first Z.order.1 up.le um.le k (ku.trans (by norm_num))
    rates.1 (fun t _=>nn.1 t) late live
  have two:=laterCorrection bounds.second Z.order.2 vp.le vm.le l (lu.trans (by norm_num))
    rates.2 (fun t _=>nn.2 t) times.1 times.2.1
  have s:e.v≤10^9*e.S:=by
    have n:=Z.integer
    have cast:(e.N.toNat:ℝ)=(e.N:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg (by omega:0≤e.N))
    have age:=Z.size.2.1
    rw [cast] at age
    nlinarith only [Z.seed.lo,age]
  have hp:0<e.v:=by linarith only [Z.seed.large]
  have cp:0<e.c:=by linarith only [Z.seed.big]
  have dp:0<e.d:=by linarith only [F.price]
  have sp:0<e.S:=by linarith only [H.start]
  have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
  have q:e.Q=10^150*e.v^2*e.v:=Z.seed.calibrated
  have room:9216*e.Q≤e.c*e.S^2:=by
    have sq:=pow_le_pow_left₀ hp.le s 2
    have mul:=mul_le_mul_of_nonneg_right sq hp.le
    rw [q,Z.small]
    nlinarith only [mul,mul_nonneg (sq_nonneg e.S) hp.le]
  have more:9216*e.Q≤e.d*(e.S+1)^2:=room.trans (mul_le_mul (show e.c≤e.d by nlinarith only [Z.large,cp]) (pow_le_pow_left₀ sp.le (show e.S≤e.S+1 by linarith) 2) (sq_nonneg _) dp.le)
  have b₁:=correction_price H qp room
  have b₂:=correction_price F qp more
  change -(144*(e.U x).mean*strength (e.U x) (e.k x))≤e.shift₁ x j ∧ e.shift₁ x j≤0 at one
  change -(144*(e.V x).mean*strength (e.V x) (e.l x))≤e.shift₂ x j ∧ e.shift₂ x j≤0 at two
  exact ⟨⟨(neg_le_neg b₁).trans one.1,one.2⟩,⟨(neg_le_neg b₂).trans two.1,two.2⟩⟩

def Env.oldGoal (e:Env) (x:e.X) (p:Pivot e.K e.P e.J):=
  let a:=sourceAddress e.burn p
  let U:=e.U x
  let V:=e.V x
  (odds ((e.W x).weight p)/e.B-e.error x (e.finalDate a.1) a.2.succ.succ.succ.succ-
    (V.unit (e.l x)*e.shift₁ x a.1+e.shift₂ x a.1))/(V.unit (e.l x)*U.unit (e.k x))

lemma Data.oldInverse {e:Env} (Z:Data e) (x:e.X) (p:Pivot e.K e.P e.J):
    let a:=sourceAddress e.burn p
    let V:=(e.V x).unit (e.l x)
    let U:=(e.U x).unit (e.k x)
    |e.oldGoal x p|≤1/e.Q ∧ ((e.W x).weight p≤1/4→0≤e.oldGoal x p) ∧
    V*(U*e.oldGoal x p+e.shift₁ x a.1)+e.shift₂ x a.1+
      e.error x (e.finalDate a.1) a.2.succ.succ.succ.succ=odds ((e.W x).weight p)/e.B:=by
  intro a V U
  have late:e.f 0≤a.1:=by rw [show e.f 0=e.burn+1 from Dates.origin ..];exact Family.pivots_late e.burn p
  have live:a.1.val<e.f e.C:=by rw [show e.f e.C=_ from Dates.endDate e.burn e.K e.P e.J Z.seed.pp Z.seed.jp];exact a.1.isLt
  have bill:=Z.shifts x late live
  have fixed:=Z.times late live
  have ⟨H,F⟩:=Z.fees x
  obtain ⟨_,_,_,_,_,_,_,_,_,unit1,_⟩:=H.rates
  obtain ⟨_,_,_,_,_,_,_,_,_,unit2,high⟩:=F.rates
  have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
  have v:0<e.v:=by linarith only [Z.seed.large]
  have cd:e.v≤e.d:=by nlinarith only [Z.small,Z.large,v]
  have d:1≤e.d:=by linarith only [F.price]
  have small:8*e.Q≤e.d^20:=by
    have le:=pow_le_pow_left₀ v.le cd 3
    have big:(10:ℝ)^150*8≤e.d:=by nlinarith only [Z.large,Z.small,Z.seed.large]
    have cost:=mul_le_mul big le (pow_nonneg v.le _) (zero_le_one.trans d)
    rw [Z.seed.calibrated]
    dsimp only [Shooting.resolution]
    nlinarith only [cost,pow_le_pow_right₀ d (show 4≤20 by decide)]
  have w:=Model.all_weights (tuned Z.seed.scales (e.core x)) p
  have low:1/e.d^20≤1/e.Q:=one_div_le_one_div_of_le qp (by linarith only [small,qp])
  exact double_inverse (by linarith only [small,Z.seed.scales.large]) Z.hot
    ⟨low.trans ((unit_weight Z.seed.scales (e.core x)).trans w.1),w.2⟩
    (Z.ghost x fixed.2.2.le _) qp small bill.1 bill.2 ⟨unit2,high⟩ unit1

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair StackClock Envelope
open SeparableLogisticBoxInverse (odds)
noncomputable section

def digitOf (j:ℕ) (side:Bool):=2*j+(if side then 0 else 1)
lemma digitOf_spec {j L:ℕ} (jc:j<L) (b:Bool):
    digitOf j b<2*L ∧ digitOf j b/2=j ∧ decide (digitOf j b%2=0)=b:=by
  cases b <;> simp [digitOf] <;> omega

def address (e:Env) (h j:ℕ) (b:Bool):=h*(2*e.L)+digitOf j b
def innerDate (e:Env) (h j:ℕ) (b:Bool):=edge e.F (2*e.M) (e.C₂-1-address e h j b)+2*e.M
def outerDate (e:Env) (h j:ℕ) (b:Bool):=edge e.F (2*e.M) (e.C₂-1-h)+(2*e.M-1-digitOf j b)
def row {n:ℕ} (b:Bool):Fin (n+2):=if b then 0 else 1

def Env.innerGoal (e:Env) (x:e.X) (h j:ℕ) (b:Bool):=
  let G:=e.G x
  let z:=G.endOfSweep (address e h j b)
  let err:=e.error x (innerDate e h j b) (row (n:=5) b).succ.succ
  (odds ((e.D x).amount h j b)/e.B-err-(e.V x).correction (e.l x) z.p z.m)/
    ((e.V x).unit (e.l x)*width (e.D x) e.α h)
def Env.outerGoal (e:Env) (x:e.X) (h j:ℕ) (b:Bool):=
  (odds ((e.G x).amount h j b)/e.B-e.error x (outerDate e h j b) (row b))/width (e.G x) e.α h

lemma before_edge {f:ℕ→ℕ} (ordered:StrictMono f) {C h:ℕ} (hc:h<C) (K:ℕ) {i:ℕ} (ic:i≤K):
    edge f K h+i<edge f K C:=by
  have g:=ordered (Nat.lt_succ_self h)
  change f h<f (h+1) at g
  have later:edge f K (h+1)≤edge f K C:=(edge_mono ordered K).monotone hc
  apply lt_of_lt_of_le _ later
  unfold edge
  rw [Nat.succ_mul]
  omega

lemma Data.innerInverse {e:Env} (Z:Data e) (x:e.X) {h j:ℕ} (hc:h<e.C) (jc:j<e.L) (b:Bool):
    let V:=e.V x
    let z:=(e.G x).endOfSweep (address e h j b)
    let err:=e.error x (innerDate e h j b) (row (n:=5) b).succ.succ
    e.innerGoal x h j b∈Set.Icc 0 1 ∧
      V.unit (e.l x)*(width (e.D x) e.α h*e.innerGoal x h j b)+V.correction (e.l x) z.p z.m+
        err=odds ((e.D x).amount h j b)/e.B:=by
  intro V z err
  obtain ⟨ic,idx,side⟩:=digitOf_spec jc b
  have ac:address e h j b<e.C₂:=by
    have v:=Nat.mul_le_mul_right (2*e.L) hc
    rw [Nat.succ_mul] at v
    dsimp only [address,Env.C₂];omega
  have date:innerDate e h j b<e.horizon:=before_edge Z.order.2 (show e.C₂-1-address e h j b<e.C₂ by omega) (2*e.M) le_rfl
  obtain ⟨H,F⟩:=Z.fees x
  obtain ⟨k,ku,up,um,_,_,_,_,_,fit,_⟩:=F.rates
  obtain ⟨n,ns,_,_,large,_,cheap⟩:=Z.size
  have np:0<(e.N.toNat:ℝ):=by exact_mod_cast (show 0<e.N.toNat by omega)
  have finance:=physical_finance H F np ns cheap
  have I:=(Z.both x).inner_feedback up.le um.le k (ku.trans (by norm_num)) fit large Z.hot finance
    (Z.ghost x date.le (row (n:=5) b).succ.succ) hc (show digitOf j b<2*(e.D x).length from ic)
  dsimp only at I
  rw [idx,side] at I
  exact I

lemma Data.outerInverse {e:Env} (Z:Data e) (x:e.X) {h j:ℕ} (hc:h<e.C₂) (jc:j<e.M) (b:Bool):
    e.outerGoal x h j b∈Set.Icc 0 1 ∧ width (e.G x) e.α h*e.outerGoal x h j b+
      e.error x (outerDate e h j b) (row b)=odds ((e.G x).amount h j b)/e.B:=by
  have date:outerDate e h j b<e.horizon:=before_edge Z.order.2 (show e.C₂-1-h<e.C₂ by omega) (2*e.M)
    (show 2*e.M-1-digitOf j b≤2*e.M by omega)
  have large:=Z.size.2.2.2.2.1
  have d:1≤e.d:=by linarith only [large]
  have power:=pow_le_pow_right₀ d (show 12≤20 by decide)
  have hp:4≤e.d^20:=(show 4≤e.d by linarith only [large]).trans (by simpa using pow_le_pow_right₀ d (show 1≤20 by decide))
  have R:=(Z.both x).second
  have weight:=R.active h hc j jc b
  have low:=one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le d) 12) power
  have floor:=R.width h hc
  have I:=normalized_inverse Z.hot hp ⟨low.trans weight.1,weight.2⟩ (Z.ghost x date.le (row b)) floor
    (by norm_num : (3:ℝ)/4≤1) (tilt:=0) (by simpa only [abs_zero,mul_zero] using (div_nonneg (by norm_num:(0:ℝ)≤4) (by positivity:0≤e.d^20)).trans floor) le_rfl
  simpa only [one_mul,sub_zero,add_zero,Env.outerGoal] using I

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock Envelope
noncomputable section
set_option exponentiation.threshold 1024

def shape (D:Schedule) (C:ℕ) (u:Tilt) (k old price:ℝ):Fin 3→ℝ:=
  ![(D.stop C).p/D.plus,(D.stop C).m/D.minus,adjust u old price k]

lemma shape_bounds {S P k old α d:ℝ} {C m:ℕ} {D:Schedule} {u:Tilt} (R:Ready D α d C m)
    (H:Hardware u k S P) (hc:1024*old≤P) (op:0≤old) (hp:D.plus=k*u.plus) (hm:D.minus=k*u.minus)
    (i:Fin 3): ![(0:ℝ),0,1/P] i≤shape D C u k old P i ∧ shape D C u k old P i≤![1,1,101/(100*P)] i:=by
  have ⟨kp,_,up,um,_⟩:=H.rates
  have pu:0<D.plus:=hp ▸ mul_pos kp up
  have mu:0<D.minus:=hm ▸ mul_pos kp um
  have unit:1/S≤1:=(div_le_one (by linarith only [H.start])).mpr (by linarith only [H.start])
  fin_cases i
  · exact ⟨div_nonneg R.origin.1.1 pu.le,(div_le_one pu).mpr R.origin.1.2⟩
  · exact ⟨div_nonneg R.origin.2.1 mu.le,(div_le_one mu).mpr R.origin.2.2⟩
  · exact narrowPriceBox (by linarith only [H.price]) hc op H.fee ⟨up.le,H.plus.2.trans unit⟩ ⟨um.le,H.minus.2.trans unit⟩

def Env.joint (e:Env) (x:e.X):e.Axis→ℝ:=
  Sum.elim (adjustOld e.δ e.r e.v e.B e.N e.burn (e.core x) (e.oldGoal x))
    (Sum.elim (Sum.elim (shape (e.D x) e.C (e.U x) (e.k x) e.v e.c)
        (fun s=>e.innerGoal x s.1 s.2.1 s.2.2))
      (Sum.elim (shape (e.G x) e.C₂ (e.V x) (e.l x) e.c e.d)
        (fun s=>e.outerGoal x s.1 s.2.1 s.2.2)))

lemma Data.fits {e:Env} (Z:Data e) (x:e.X):e.joint x∈e.X:=by
  have H:=Z.seed.scales
  have qp:1≤e.Q:=by linarith only [H.large]
  have vc:0<e.v:=by linarith only [Z.seed.large]
  have cc:1≤e.c:=by linarith only [Z.seed.big]
  have vs:e.v≤e.c:=by nlinarith only [Z.small,vc]
  have q:e.Q≤resolution e.c:=by
    have m:=mul_le_mul (show (10:ℝ)^150≤e.c by nlinarith only [Z.small,Z.seed.large])
      (pow_le_pow_left₀ vc.le vs 3) (pow_nonneg vc.le _) (by linarith only [cc])
    rw [Z.seed.calibrated]
    dsimp only [Shooting.resolution,resolution]
    nlinarith only [m,pow_le_pow_right₀ cc (show 4≤12 by decide)]
  have heatQ:ThermalResolution.heat e.Q≤e.B:=by
    apply le_trans _ Z.seed.heat
    have lg:=Real.log_le_log (zero_lt_one.trans_le qp) q
    apply mul_le_mul q _ _ (zero_le_one.trans (qp.trans q))
    · linarith only [lg]
    · linarith only [Real.log_nonneg qp]
  have old: adjustOld e.δ e.r e.v e.B e.N e.burn (e.core x) (e.oldGoal x)∈Controls e.K e.P e.τ e.v e.Q:=by
    apply target_box H heatQ Z.seed.len _ _ (fun p=>(Z.oldInverse x p).1)
    intro k s j side
    have win:=tuned H (e.core x)
    exact (Z.oldInverse x (.aux k s j side)).2.1 ((Model.aux_weight win k s j side).2.trans (by linarith only [win.bk,win.ku]))
  obtain ⟨A,B⟩:=Z.fees x
  obtain ⟨R,T,_⟩:=Z.both x
  have each(a:e.Axis): e.lo a≤e.joint x a ∧ e.joint x a≤e.hi a:=by
    rcases a with a|(a|a)
    · exact ⟨old.1 a,old.2 a⟩
    · rcases a with i|⟨h,j,b⟩
      · exact shape_bounds R A (by nlinarith only [Z.small,vc]:1024*e.v≤e.c) vc.le rfl rfl i
      · exact (Z.innerInverse x h.isLt j.isLt b).1
    · rcases a with i|⟨h,j,b⟩
      · exact shape_bounds T B (by nlinarith only [Z.large,cc]:1024*e.c≤e.d) (zero_le_one.trans cc) rfl rfl i
      · exact (Z.outerInverse x h.isLt j.isLt b).1
  exact ⟨fun i=>(each i).1,fun i=>(each i).2⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine
