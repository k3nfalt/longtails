import LongTails.Proofs.SeparableLogisticNestedLifts.Continuity

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock Envelope
open SeparableLogisticMixedBurn (Good terminal)
noncomputable section

structure Burn (e:Env):Prop where
  odd:Odd e.N
  done:terminal e.N (Startup.integerState e.N e.burn)
  live:∀t<e.burn,Good e.N (Startup.integerState e.N t) ∧ ¬terminal e.N (Startup.integerState e.N t)

variable {e:Env} {x:e.X}

lemma landed {C J:ℕ} {p S:ℝ} (x:Local C J p) (D:Schedule) (h:Hardware (tiltAt S x) (fee x) S p)
    (init₁:(D.stop C).p/D.plus=x.val (.inl 0)) (init₂:(D.stop C).m/D.minus=x.val (.inl 1))
    (pu:D.plus=fee x*(tiltAt S x).plus) (mu:D.minus=fee x*(tiltAt S x).minus):
    D.stop C=⟨fee x-D.plus*S,fee x-D.minus*S⟩:=by
  have ⟨kp,_,up,um,_⟩:=h.rates
  have p₁:0<D.plus:=pu ▸ mul_pos kp up
  have p₂:0<D.minus:=mu ▸ mul_pos kp um
  have q:=SeparableLogisticPairExtension.launch (k:=fee x) (by linarith only [h.start]:0<S)
    (show 0≤x.val (.inl 0) from x.property.1 (.inl 0)) (show 0≤x.val (.inl 1) from x.property.1 (.inl 1))
  have left:fee x-D.plus*S=D.plus*x.val (.inl 0):=by rw [pu];exact q.1
  have right:fee x-D.minus*S=D.minus*x.val (.inl 1):=by rw [mu];exact q.2
  rw [left,right]
  cases eq:D.stop C with
  | mk a b=>
    rw [eq] at init₁ init₂
    exact congrArg₂ Scores.mk (by linarith only [(div_eq_iff p₁.ne').mp init₁,mul_comm D.plus (x.val (.inl 0))])
      (by linarith only [(div_eq_iff p₂.ne').mp init₂,mul_comm D.minus (x.val (.inl 1))])

structure Matched (e:Env) (x:e.X):Prop where
  data:Data e
  inner:Layer e.f e.C (e.D x) (e.source x) (e.U x) (e.k x)
  outer:Layer e.F e.C₂ (e.G x) (e.seven x) (e.V x) (e.l x)
  aligned:Aligned (e.core x) e.δ e.r e.B e.N e.burn
  seed:∀p,prescribed e.δ e.r e.v e.N (e.core x) p=e.oldGoal x p
  first:(e.U x).cost (e.k x) e.v=e.c
  second:(e.V x).cost (e.l x) e.c=e.d
  eq:e.joint x=x.val

lemma Data.matched (Z:Data e) (B:Burn e):∃x:e.X,Matched e x:=by
  obtain ⟨x,fx⟩:=Z.fixed
  have seed:=atFix Z.seed.scales (e.oldGoal x) (show adjustOld e.δ e.r e.v e.B e.N e.burn (e.core x) (e.oldGoal x)=(e.core x).val from funext fun i=>congrFun fx (.inl i))
  obtain ⟨H,F⟩:=Z.fees x
  have from₁:=landed (e.inner x) (e.D x) H (congrFun fx (.inr (.inl (.inl 0)))) (congrFun fx (.inr (.inl (.inl 1)))) rfl rfl
  have from₂:=landed (e.outer x) (e.G x) F (congrFun fx (.inr (.inr (.inl 0)))) (congrFun fx (.inr (.inr (.inl 1)))) rfl rfl
  have f₀:e.f 0=e.burn+1:=Dates.origin ..
  have F₀:e.F 0=e.f 0:=by simp [Env.F,StackClock.next]
  have fp:0<e.f 0:=by omega
  have mass:cumulative (e.source x) (e.f 0)=e.S:=by
    rw [f₀];exact (baseMass (e.W x) ..).trans (terminalMass _ _ (by linarith only [Z.integer]) B.live B.done)
  have mid:cumulative (e.seven x) (e.F 0)=e.S+1:=by
    rw [F₀,show cumulative (e.seven x) (e.f 0)=cumulative (e.source x) (e.f 0)+1 from StackClock.launch (e.D x) _ fp le_rfl,mass]
  have pay:=Z.ledger x
  have ready:=Z.both x
  refine ⟨x,Z,⟨Z.order.1,fp,ready.first.positive,H.rates.2.1.trans_lt (by norm_num),rfl,rfl,rfl,pay.1,?_⟩,
    ⟨Z.order.2,by omega,ready.second.positive,F.rates.2.1.trans_lt (by norm_num),rfl,rfl,rfl,pay.2,?_⟩,
    ⟨Z.seed.scales,seed.1,Z.integer,B.odd,B.done,B.live,Z.seed.kp,Z.seed.pp⟩,seed.2,
    costAtFix H.rates.1 (congrFun fx (.inr (.inl (.inl 2)))).symm,
    costAtFix F.rates.1 (congrFun fx (.inr (.inr (.inl 2)))).symm,fx⟩
  · rw [mass];exact from₁
  · rw [mid];exact from₂

lemma Matched.baseRead (A:Matched e x) (t:ℕ):
    orbit (e.A₅ x) (e.source x) t=readout e.δ e.r e.N e.v (e.core x) ((e.W x).coefficients e.N e.burn t):=by
  let f:=projected e.δ e.r (e.core x)
  have R:=A.data.seed.scales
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
      ((e.W x).coefficients e.N e.burn t) (e.source x t) i).symm

lemma Matched.baseContact (A:Matched e x) (p:Pivot e.K e.P e.J):
    let j:=sourceAddress e.burn p
    let t:=e.finalDate j.1
    let i:=j.2.succ.succ.succ.succ
    orbit (e.A₉ x) (e.nine x) t i+e.error x t i=SeparableLogisticBoxInverse.odds ((e.W x).weight p)/e.B:=by
  intro j t i
  have live:j.1.val<e.f e.C:=by rw [show e.f e.C=_ from Dates.endDate e.burn e.K e.P e.J A.data.seed.pp A.data.seed.jp];exact j.1.isLt
  have one:=(A.inner.stamped (e.A₅ x) live).1
  have n:0<e.L:=A.data.seed.lp
  have mid: e.middleDate j.1<e.F e.C₂:=by rw [show e.F e.C₂=edge e.f (2*e.L) e.C from boundary _ _ _ (by omega)];exact (stamp_bounds _ live).2
  have two:=(A.outer.stamped (e.A₇ x) mid).1
  change orbit (e.A₉ x) (e.nine x) t=full (e.V x) (e.l x) (e.z₂ x j.1) (orbit (e.A₇ x) (e.seven x) (e.middleDate j.1)) at two
  change orbit (e.A₇ x) (e.seven x) (e.middleDate j.1)=full (e.U x) (e.k x) (e.z₁ x j.1) (orbit (e.A₅ x) (e.source x) j.1) at one
  rw [two,one,A.baseRead]
  change (e.V x).unit (e.l x)*((e.U x).unit (e.k x)*readout e.δ e.r e.N e.v (e.core x) ((e.W x).coefficients e.N e.burn j.1) j.2+e.shift₁ x j.1)+e.shift₂ x j.1+_=_
  have s:=A.aligned.raw_pivot p
  change readout e.δ e.r e.N e.v (e.core x) ((e.W x).coefficients e.N e.burn j.1) j.2=prescribed e.δ e.r e.v e.N (e.core x) p at s
  rw [s,A.seed p]
  exact (A.data.oldInverse x p).2.2

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair StackClock Envelope
open SeparableLogisticBoxInverse (odds)
noncomputable section

def activeTarget (D:Schedule) (h j:ℕ) (side:Bool):=if side then D.left h j else D.right h j

lemma reflected {J:ℕ} {j:ℕ} (jc:j<J) (b:Bool):
    let d:=2*J-1-digitOf j b
    d<2*J ∧ J-1-d/2=j ∧ decide (d%2=1)=b:=by
  intro d
  cases b <;> simp only [d,digitOf,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> try omega
  all_goals constructor <;> first | omega | (simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)

lemma reverse_address {h C K i:ℕ} (hc:h<C) (ic:i<K):
    C*K-1-(h*K+i)=(C-1-h)*K+(K-1-i):=by
  have c:C=(C-1-h)+h+1:=by omega
  have len:C*K=(C-1-h)*K+h*K+K:=by conv_lhs=>rw [c,Nat.succ_mul,Nat.add_mul]
  omega

lemma local_target {C J:ℕ} {P S α:ℝ} {x:Local C J P} (w:ℕ→ℝ) {T:ℕ→ℕ→Bool→ℝ}
    (eq:∀(h:Fin C) (j:Fin J) b,T h j b=x.val (.inr (h,j,b))) {h j:ℕ} (hc:h<C) (jc:j<J) (b:Bool):
    let D:=weighted w (tiltAt S x) (fee x) α J (knob x)
    activeTarget D h j b=width D α h*T h j b:=by
  intro D
  have same:knob x h j b=T h j b:=by
    simp only [knob,coords,dite_eq_left (show h<C ∧ j<J from ⟨hc,jc⟩)]
    exact (eq ⟨h,hc⟩ ⟨j,jc⟩ b).symm
  cases b <;> change width D α h*knob x h j _=_ <;> rw [same]

variable {e:Env} {x:e.X}
lemma Matched.targets (A:Matched e x):
    (∀h<e.C,∀j<e.L,∀b,activeTarget (e.D x) h j b=width (e.D x) e.α h*e.innerGoal x h j b) ∧
    (∀h<e.C₂,∀j<e.M,∀b,activeTarget (e.G x) h j b=width (e.G x) e.α h*e.outerGoal x h j b):=by
  exact ⟨fun _ hc _ jc b=>local_target (e.mass x) (fun h j b=>congrFun A.eq (.inr (.inl (.inr (h,j,b))))) hc jc b,
    fun _ hc _ jc b=>local_target (flat (e.D x)) (fun h j b=>congrFun A.eq (.inr (.inr (.inr (h,j,b))))) hc jc b⟩

lemma Matched.innerContact (A:Matched e x) {h j:ℕ} (hc:h<e.C) (jc:j<e.L) (b:Bool):
    let t:=innerDate e h j b
    let i:=(row (n:=5) b).succ.succ
    orbit (e.A₉ x) (e.nine x) t i+e.error x t i=odds ((e.D x).amount h j b)/e.B:=by
  intro t i
  let d:=2*e.L-1-digitOf j b
  let H:=e.C-1-h
  let a:=H*(2*e.L)+d
  have ⟨dc,idx,side⟩:=reflected jc b
  change d<2*e.L at dc
  change e.L-1-d/2=j at idx
  change decide (d%2=1)=b at side
  have pos:H<e.C:=by dsimp only [H];omega
  have addr:e.C₂-1-address e h j b=a:=reverse_address hc (digitOf_spec jc b).1
  have mirror:e.C₂-1-a=address e h j b:=by
    have high:address e h j b<e.C₂:=by
      have k:=Nat.mul_le_mul_right (2*e.L) hc
      rw [Nat.succ_mul] at k
      have i':=(digitOf_spec jc b).1
      dsimp only [address,Env.C₂];omega
    omega
  have v:=nativeRead A.inner A.outer (e.A₅ x) pos dc
  dsimp only at v
  let V:=e.V x
  let k:=e.l x
  let z:=(e.G x).endOfSweep (address e h j b)
  have val:orbit (e.A₉ x) (e.nine x) t i=V.unit k*activeTarget (e.D x) h j b+V.correction k z.p z.m:=by
    change orbit (e.A₉ x) (e.nine x) (edge e.F (2*e.M) a+2*e.M) ((if d%2=1 then (0:Fin 7) else 1).succ.succ)=
      V.unit k*(if d%2=1 then (e.D x).left (e.C-1-H) (e.L-1-d/2) else (e.D x).right (e.C-1-H) (e.L-1-d/2))+
      V.correction k ((e.G x).endOfSweep (e.C₂-1-a)).p ((e.G x).endOfSweep (e.C₂-1-a)).m at v
    rw [mirror,idx,show e.C-1-H=h by dsimp only [H];omega] at v
    dsimp only [t,innerDate];rw [addr]
    dsimp only [i,z,row,activeTarget]
    cases b <;> simp_all only [decide_eq_true_eq,decide_eq_false_iff_not,ite_true,ite_false,Bool.false_eq_true]
  rw [val,A.targets.1 _ hc _ jc b]
  exact (A.data.innerInverse x hc jc b).2

lemma Matched.outerContact (A:Matched e x) {h j:ℕ} (hc:h<e.C₂) (jc:j<e.M) (b:Bool):
    let t:=outerDate e h j b
    let i:=row b
    orbit (e.A₉ x) (e.nine x) t i+e.error x t i=odds ((e.G x).amount h j b)/e.B:=by
  intro t i
  let H:=e.C₂-1-h
  let d:=2*e.M-1-digitOf j b
  have ⟨dc,idx,side⟩:=reflected jc b
  change d<2*e.M at dc
  change e.M-1-d/2=j at idx
  change decide (d%2=1)=b at side
  have val:=A.outer.readPair (e.A₇ x) (show H<e.C₂ by dsimp only [H];omega) dc.le
  change orbit (e.A₉ x) (e.nine x) t=full (e.V x) (e.l x) ((e.G x).during (e.C₂-1-H) d) _ at val
  rw [val]
  have eq:(e.G x).during (e.C₂-1-H) d=(e.G x).pre h j b:=by
    rw [Schedule.during,show (e.G x).length=e.M from rfl,ite_eq_left dc,idx,side,show e.C₂-1-H=h by dsimp only [H];omega]
  rw [eq]
  have read:full (e.V x) (e.l x) ((e.G x).pre h j b) (orbit (e.A₇ x) (e.seven x) (e.F H)) i=activeTarget (e.G x) h j b:=by
    dsimp only [i,row,activeTarget]
    cases b
    · exact (e.G x).entryRead h j false
    · exact (e.G x).entryRead h j true
  rw [read,A.targets.2 _ hc _ jc b]
  exact (A.data.outerInverse x hc jc b).2

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
noncomputable section

structure Geometry {n:ℕ} (G:Fin n→Fin n→ℝ) (P:ℝ) where
  points:Fin n→Space n
  dual:Fin n→ℝ
  positive:∀i,0≤dual i
  sum:∑i,dual i=P
  read:∀i,readVec points dual i=1
  norm:∀i,‖points i‖≤1
  dot:∀i j,⟪points i,points j⟫=G i j

lemma Geometry.lift {n:ℕ} {G:Fin n→Fin n→ℝ} {u:Tilt} {k S C p:ℝ} (g:Geometry G C)
    (H:StackClock.Hardware u k S p) (cp:0≤C) (cost:u.cost k C=p):
    Nonempty (Geometry (matrix u k G) p):=by
  obtain ⟨kp,ku,up,um,_,_,_,_,_,fit,_⟩:=H.rates
  have unit:0<u.unit k:=by linarith only [fit]
  obtain ⟨positive,total,reading⟩:=separation u kp (ku.trans (by norm_num)) cp up.le um.le unit g.points g.dual g.positive g.sum g.read
  rw [cost] at total
  have lim:=norms u kp.le (ku.trans_lt (by norm_num)) unit.le g.points g.norm
  exact ⟨⟨_,_,positive,total,reading,lim.1,Family.liftedGram u kp.le (ku.trans_lt (by norm_num)) unit.le g.points G g.dot⟩⟩

variable {e:Env} {x:e.X}
lemma Matched.geometry₅ (A:Matched e x):Nonempty (Geometry (e.A₅ x) e.v):=by
  let w:=e.W x
  let f:=projected e.δ e.r (e.core x)
  let k:=w.Kx
  let s:=slope e.N (e.core x)
  let u₀:=helper e.N (e.core x)
  let oldRows:=FiveGram.row f k s u₀ w.h
  let q:=FiveGram.dual f k s u₀ w.h
  have Z:=A.data.seed.scales
  have gates:=(gateFit (e.core x) Z.time.noise.le).core
  have src:=source Z.size (e.core x)
  have cap:1000≤e.v*e.δ:=by linarith only [Z.separated]
  obtain ⟨_,_,kp,_,ku,mult,room,cost⟩:=FiveGram.bounds Z.core gates.1 gates.2.1 src.2.2.1.le src.2.2.2.1 cap
  change 0<k at kp
  change k≤1/2 at ku
  change 0<1-k*s^2 at mult
  change f.z≤1-6*k at room
  change FiveGram.price f k s u₀=e.v at cost
  have k1:k<1:=ku.trans_lt (by norm_num)
  have un:u₀≤ -1:=by change -2+25*s/8≤ -1; have h:s≤1/100:=src.2.2.2.1;linarith only [h]
  have ub:|u₀|≤2:=by change |-2+25*s/8|≤2;rw [abs_le];constructor <;> linarith only [src.2.2.1,src.2.2.2.1]
  have hs:|w.h|≤k:=by
    have eq:w.h=k*(s*(Shooting.launch (e.core x) true-Shooting.launch (e.core x) false)/e.N):=by dsimp [w,Env.W,physical,k,s];ring
    rw [eq,abs_mul,abs_of_pos kp]
    exact mul_le_of_le_one_right kp.le (src.2.2.2.2.trans (by norm_num))
  have bounds:=Z.core.bounds gates.1 gates.2.1
  have box:SeparableLogisticMixedGates.Box f e.δ:=bounds.1
  have ang:f.a∈Set.Ico (0:ℝ) 1:=by rw [box.angle];exact ⟨by linarith only [Z.core.tiny],by linarith only [Z.core.pos]⟩
  have fm:0≤f.m:=Z.core.pos.le.trans box.m_range.1
  have fs:0<f.s:=by
    have lo:=bounds.2.1
    change 46/100≤f.s*((e.N:ℝ)/2) at lo
    exact pos_of_mul_pos_left (by linarith only [lo] : 0<f.s*((e.N:ℝ)/2)) (by linarith only [Z.size])
  have nn:∀i,0≤q i:=FiveGram.positive f kp ku src.2.2.1.le un (hs.trans ku) ang
    (by linarith only [box.first.1]) (by linarith only [box.multiple.1]) fs mult
  have sm:(∑i,q i)=e.v:=(FiveGram.mass f ang.2 fs).trans cost
  have rd(i:Fin 5):readVec oldRows q i=1:=by
    simp only [readVec,oldRows,q,sum_inner,real_inner_smul_left,FiveGram.rowGram f kp.le k1 mult.le]
    exact FiveGram.intercepts f kp k1 ang.2 fs fm mult i
  have dot(i j:Fin 5):⟪oldRows i,oldRows j⟫=gramAt e.δ e.r e.N e.v (e.core x) i j:=by
    have entry:=FiveGram.rowRead (v:=s) (u:=u₀) (h:=w.h) f kp k1 mult fm fs.le (fun a:Fin 5=>if a=i then 1 else 0) j
    change ⟪∑a : Fin 5,(if a=i then (1:ℝ) else 0) • oldRows a,oldRows j⟫=gramAt e.δ e.r e.N e.v (e.core x) i j at entry
    simpa only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using entry
  exact ⟨⟨oldRows,q,nn,sm,rd,(FiveGram.radius_bounds f kp ku mult ub hs fm fs room).1,dot⟩⟩

lemma Matched.geometry₇ (A:Matched e x):Nonempty (Geometry (e.A₇ x) e.c):=by
  obtain ⟨g⟩:=A.geometry₅
  exact g.lift (A.data.fees x).1 (by linarith only [A.data.seed.large]) A.first

lemma Matched.symmetry (A:Matched e x) (i j:Fin 9):e.A₉ x i j=e.A₉ x j i:=by
  obtain ⟨g⟩:=A.geometry₇
  obtain ⟨v⟩:=g.lift (A.data.fees x).2 (by linarith only [A.data.seed.big]) A.second
  exact (v.dot i j).symm.trans ((real_inner_comm ..).trans (v.dot j i))

lemma Matched.physical (A:Matched e x) {p:Params} (hn:(p.n:ℕ)=9) {g:ℝ}
    (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:e.d*g^2=1):
    ∃r₀:Fin 9→Space 9,(margin (SeparableLogisticPairExtension.data hn r₀)=p.γ ∧ radius (SeparableLogisticPairExtension.data hn r₀)=p.R) ∧
      ∀i j,⟪r₀ i,r₀ j⟫=e.A₉ x i j:=by
  obtain ⟨q⟩:=A.geometry₇
  have F:=(A.data.fees x).2
  obtain ⟨kp,ku,up,um,_,_,_,_,_,fit,_⟩:=F.rates
  have unit:0<(e.V x).unit (e.l x):=by linarith only [fit]
  exact ⟨rows (e.V x) (e.l x) q.points,realized hn _ kp (ku.trans (by norm_num)) (by linarith only [A.data.seed.big]:0≤e.c)
    up.le um.le unit _ _ q.positive q.sum q.read q.norm gp rp actual (by rw [A.second];exact fee),
    Family.liftedGram _ kp.le (ku.trans_lt (by norm_num)) unit.le _ _ q.dot⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine
