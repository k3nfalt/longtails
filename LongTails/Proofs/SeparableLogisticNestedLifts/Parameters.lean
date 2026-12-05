import LongTails.Proofs.SeparableLogisticNestedLifts.Correction
import LongTails.Proofs.SeparableLogisticPairExtension.Precision

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open StackClock
noncomputable section
set_option exponentiation.threshold 1024

structure Env where
  δ:ℝ
  r:ℝ
  N:ℤ
  burn:ℕ
  K:ℕ
  P:ℕ
  τ:ℝ
  Q:ℝ
  v:ℝ
  c:ℝ
  d:ℝ
  B:ℝ

variable (e:Env)
def Env.J:=sweepLength e.v
def Env.L:=sweepLength e.c
def Env.M:=sweepLength e.d
def Env.C:=Dates.count e.K e.P e.J
def Env.C₂:=e.C*(2*e.L)
def Env.α:=1/(10^6*(e.N.toNat:ℝ))
def Env.S:=launchMass e.N
def Env.f:=Dates.time e.burn e.P e.J
def Env.F:=StackClock.next e.f (2*e.L)
def Env.horizon:=StackClock.edge e.F (2*e.M) e.C₂
abbrev LocalAxis (C J:ℕ):= Fin 3 ⊕ (Fin C×Fin J×Bool)
abbrev Env.Axis:=Shooting.Axis e.K e.P e.J ⊕ (LocalAxis e.C e.L ⊕ LocalAxis e.C₂ e.M)
def lower {C J:ℕ} (p:ℝ) : LocalAxis C J→ℝ:=Sum.elim ![0,0,1/p] (fun _=>0)
def upper {C J:ℕ} (p:ℝ) : LocalAxis C J→ℝ:=Sum.elim ![1,1,101/(100*p)] (fun _=>1)
def Env.lo:e.Axis→ℝ:=Sum.elim (Shooting.low e.τ (1/e.Q)) (Sum.elim (lower e.c) (lower e.d))
def Env.hi:e.Axis→ℝ:=Sum.elim (Shooting.high e.τ (1/e.Q)) (Sum.elim (upper e.c) (upper e.d))
abbrev Env.X:=Set.Icc e.lo e.hi
abbrev Local (C J:ℕ) (p:ℝ):=Set.Icc (lower (C:=C) (J:=J) p) (upper p)

def Env.core (x:e.X) : Shooting.Controls e.K e.P e.τ e.v e.Q :=
  ⟨fun i=>x.val (.inl i),fun i=>x.property.1 (.inl i),fun i=>x.property.2 (.inl i)⟩
def Env.inner (x:e.X) : Local e.C e.L e.c :=
  ⟨fun i=>x.val (.inr (.inl i)),fun i=>x.property.1 (.inr (.inl i)),fun i=>x.property.2 (.inr (.inl i))⟩
def Env.outer (x:e.X) : Local e.C₂ e.M e.d :=
  ⟨fun i=>x.val (.inr (.inr i)),fun i=>x.property.1 (.inr (.inr i)),fun i=>x.property.2 (.inr (.inr i))⟩

section
variable {C J:ℕ} {p:ℝ}
def knob (x:Local C J p) (h j:ℕ) (b:Bool):=StackClock.coords (fun i=>x.val (.inr i)) h j b
def tiltAt (S:ℝ) (x:Local C J p):=tilt S (x.val (.inl 0)) (x.val (.inl 1))
def fee (x:Local C J p):=x.val (.inl 2)
lemma coord (x:Local C J p) (h j:ℕ) (b:Bool):knob x h j b∈Set.Icc (0:ℝ) 1:=
  coord_box (fun a=>⟨x.property.1 (.inr a),x.property.2 (.inr a)⟩) h j b
lemma knobs {S:ℝ} (sp:2≤S) (pp:1000≤p) (x:Local C J p):Hardware (tiltAt S x) (fee x) S p:=by
  have y:x.val (.inl 0)∈Set.Icc (0:ℝ) 1:=⟨x.property.1 (.inl 0),x.property.2 (.inl 0)⟩
  have z:x.val (.inl 1)∈Set.Icc (0:ℝ) 1:=⟨x.property.1 (.inl 1),x.property.2 (.inl 1)⟩
  have h:=tilt_range sp y.1 z.1 (by linarith only [sp,y.2]) (by linarith only [sp,z.2])
  exact ⟨pp,sp,⟨x.property.1 (.inl 2),x.property.2 (.inl 2)⟩,⟨h.1,h.2.1⟩,h.2.2⟩
end

def Env.W (x:e.X):=physical e.δ e.r e.N e.v (e.core x)
def Env.source (x:e.X) (t:ℕ) (i:Fin 5):=(e.W x).amount ((e.W x).calendarMark e.N e.burn t i)
def Env.mass (x:e.X):=reversedWeight (e.W x) e.N e.burn
def Env.U (x:e.X):=tiltAt e.S (e.inner x)
def Env.V (x:e.X):=tiltAt (e.S+1) (e.outer x)
def Env.k (x:e.X):=fee (e.inner x)
def Env.l (x:e.X):=fee (e.outer x)
def Env.D (x:e.X):=weighted (e.mass x) (e.U x) (e.k x) e.α e.L (knob (e.inner x))
def Env.G (x:e.X):=weighted (flat (e.D x)) (e.V x) (e.l x) e.α e.M (knob (e.outer x))
def Env.seven (x:e.X):=extended e.f e.C (e.D x) (e.source x)
def Env.nine (x:e.X):=extended e.F e.C₂ (e.G x) (e.seven x)
def Env.A₅ (x:e.X):=gramAt e.δ e.r e.N e.v (e.core x)
def Env.A₇ (x:e.X):=matrix (e.U x) (e.k x) (e.A₅ x)
def Env.A₉ (x:e.X):=matrix (e.V x) (e.l x) (e.A₇ x)
def tag {n:ℕ} (f:ℕ→ℕ) (C J:ℕ) (old:ℕ→Fin n→Option Bool) (t:ℕ): Fin (n+2)→Option Bool:=
  match whereAt f C (2*J) t with
  | .early j=>let z:=if j=0 then none else some false;join z z (old j)
  | .ordinary h i=>join (some false) (some false) (old (f h+i))
  | .proper _ d=>let side:=decide (d%2=1)
                 join (if side then none else some false) (if side then some false else none) (fun _=>some false)
def Env.tag₅:=tailAt (K:=e.K) (P:=e.P) (J:=e.J) e.N e.burn
def Env.tag₇:=tag e.f e.C e.L e.tag₅
def Env.tag₉:=tag e.F e.C₂ e.M e.tag₇
def Env.error (x:e.X):=ghost e.B (1/e.d^20) e.tag₉ (e.A₉ x) (orbit (e.A₉ x) (e.nine x))

structure Data (e:Env) : Prop where
  seed:Family.Parameters e.δ e.r e.v e.c e.B e.τ e.Q e.N e.burn e.K e.P
  small:e.c=10^200*e.v
  large:e.d=10^200*e.c
  integer:100000≤e.N
  hot:ThermalResolution.heat (e.d^20)≤e.B

lemma Data.size {e:Env} (Z:Data e) :
    1000≤e.N.toNat ∧ (e.N.toNat:ℝ)≤e.S ∧ 4≤e.S ∧ e.S+1≤e.d ∧
    10^6≤e.d ∧ e.d≤(e.N.toNat:ℝ)^6 ∧ 10^12*e.c≤e.d :=by
  have inz:=Z.integer
  have ni:e.N.toNat≥100000:=by omega
  have cast:(e.N.toNat:ℝ)=(e.N:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0≤e.N))
  have caps:=launchMass_bounds (N:=e.N) (by omega)
  change 8*(e.N:ℝ)≤e.S ∧ e.S≤10*(e.N:ℝ) at caps
  have np:(100000:ℝ)≤e.N:=by exact_mod_cast Z.integer
  have huge:10^91≤(e.N:ℝ):=by linarith only [Z.seed.large,Z.seed.lo]
  have power:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^91) huge 5
  have P':e.d=10^400*e.v:=by rw [Z.large,Z.small];ring
  have xp:0<e.v:=by linarith only [Z.seed.large]
  have raw:e.d≤(e.N:ℝ)^6:=by
    rw [P']
    nlinarith only [mul_le_mul_of_nonneg_right power (show 0≤(e.N:ℝ) by linarith only [np]),Z.seed.lo,np]
  rw [cast]
  refine ⟨by omega,by linarith only [np,caps.1],by linarith only [np,caps.1],?_,?_,raw,?_⟩ <;>
    nlinarith only [P',Z.seed.hi,Z.seed.large,caps.2,Z.large,Z.small,xp]

lemma Data.both {e:Env} (Z:Data e) (x:e.X):TwoReady (e.D x) (e.G x) e.α e.d e.C:=by
  obtain ⟨n,age,old,supply,lg,cost,sep⟩:=Z.size
  have H:=knobs (by linarith only [old]:2≤e.S) (by linarith only [Z.seed.big]:1000≤e.c) (e.inner x)
  have F:=knobs (by linarith only [old]:2≤e.S+1) (by linarith only [lg]:1000≤e.d) (e.outer x)
  have W:=tuned Z.seed.scales (e.core x)
  have cheap:e.v≤e.d:=by nlinarith only [Z.small,Z.large,Z.seed.large]
  have pp:0<e.v:=by linarith only [Z.seed.large]
  have vs:1/e.d^4≤1/e.v^4:=one_div_le_one_div_of_le (pow_pos pp 4) (pow_le_pow_left₀ pp.le cheap 4)
  have lower' (h:ℕ) (hc:h<e.C):1/e.d^4≤e.mass x h:=
    vs.trans ((min_weight Z.seed.scales (e.core x)).trans ((reversedBounds W e.N e.burn h hc Z.seed.pp Z.seed.jp).1))
  have high (h:ℕ) (hc:h<e.C):e.mass x h≤25:=by
    exact (Dates.payment W e.N e.burn (e.C-1-h) (show e.C-1-h<e.C by omega) Z.seed.pp Z.seed.jp).2
  exact twoReady H F n age old sep supply lg cost (e.mass x) lower' high _ _ (fun _ _ _ _=>coord ..) (fun _ _ _ _=>coord ..)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
noncomputable section

lemma unitLift {n:ℕ} {u:Tilt} {k S P:ℝ} (H:Hardware u k S P) {G:Fin n→Fin n→ℝ}
    (bound:∀i j,|G i j|≤1) (i j:Fin (n+2)) : |matrix u k G i j|≤1:=by
  obtain ⟨kp,ku,up,um,_,_,_,_,_,ul,uu⟩:=H.rates
  have s:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) H.start
  have p:|-(k*u.plus)|≤1:=by rw [abs_neg,abs_of_pos (mul_pos kp up)];nlinarith only [mul_le_mul H.fee.2 H.plus.2 up.le (by positivity [show 0<P by linarith only [H.price]]),mul_le_mul ku (H.plus.2.trans s) up.le (by norm_num:(0:ℝ)≤1/4)]
  have m:|-(k*u.minus)|≤1:=by rw [abs_neg,abs_of_pos (mul_pos kp um)];nlinarith only [mul_le_mul ku (H.minus.2.trans s) um.le (by norm_num:(0:ℝ)≤1/4)]
  have q:|2*k-1|≤1:=abs_le.mpr ⟨by linarith only [kp],by linarith only [ku]⟩
  have diag:|(1:ℝ)|≤1:=by norm_num
  have z:0≤u.unit k:=by linarith only [ul]
  have core(a b:Fin n):|u.unit k*G a b+(1-u.unit k)|≤1:=by
    have v:=abs_le.mp (bound a b)
    exact abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left v.1 z,uu],
      by nlinarith only [mul_le_mul_of_nonneg_left v.2 z]⟩
  refine Fin.cases ?_ (fun h=>Fin.cases ?_ (fun t=>?_) h) i
  · exact Fin.cases diag (fun h=>Fin.cases q (fun _=>p) h) j
  · exact Fin.cases q (fun h=>Fin.cases diag (fun _=>m) h) j
  · exact Fin.cases p (fun h=>Fin.cases m (fun a=>core t a) h) j

lemma Data.gram {e:Env} (Z:Data e) (x:e.X) (i j:Fin 9):|e.A₉ x i j|≤1:=by
  obtain ⟨_,_,s,_,d,_,_⟩:=Z.size
  have h:=knobs (by linarith only [s]:2≤e.S) (by linarith only [Z.seed.big]:1000≤e.c) (e.inner x)
  have g:=knobs (by linarith only [s]:2≤e.S+1) (by linarith only [d]:1000≤e.d) (e.outer x)
  exact unitLift g (unitLift h (gram_unit Z.seed.scales.core Z.seed.scales.time Z.seed.scales.size Z.seed.scales.separated (e.core x))) i j

lemma Data.clock {e:Env} (Z:Data e):(e.horizon:ℝ)≤e.d^8:=by
  have lg:=Z.size.2.2.2.2.1
  have dp:0<e.d:=by linarith only [lg]
  have cp:0<e.c:=by linarith only [Z.seed.big]
  have lp:0<2*e.L:=by
    have h:(0:ℝ)<9*e.c/5:=by positivity
    have j:=h.trans_le (Nat.le_ceil _);change 0<(e.L:ℝ) at j
    have : 0<e.L:=by exact_mod_cast j
    omega
  have addr:e.horizon=edge e.f (2*e.L) e.C+e.C₂*(2*e.M):=by
    unfold Env.horizon edge Env.F Env.C₂
    rw [boundary _ _ _ lp];rfl
  have time:(edge e.f (2*e.L) e.C:ℝ)≤e.c^6:=Z.seed.horizon
  have cd:e.c≤e.d:=by nlinarith only [Z.large,cp]
  have time':(edge e.f (2*e.L) e.C:ℝ)≤e.d^6:=time.trans (pow_le_pow_left₀ cp.le cd 6)
  have cnt:e.C₂≤edge e.f (2*e.L) e.C:=Nat.le_add_left _ _
  have mass: (e.C₂:ℝ)≤e.d^6:=(Nat.cast_le.mpr cnt).trans time'
  have M':(e.M:ℝ)<9*e.d/5+1:=Nat.ceil_lt_add_one (by positivity)
  have r:(2:ℝ)*(e.M:ℝ)≤4*e.d:=by linarith only [lg,M']
  rw [addr];push_cast
  have prod:=mul_le_mul mass r (by positivity) (pow_nonneg dp.le 6)
  have x:e.d^6≤e.d^7:=pow_le_pow_right₀ (by linarith only [lg]) (by decide)
  have y:=mul_le_mul_of_nonneg_right (show 5≤e.d by linarith only [lg]) (pow_nonneg dp.le 7)
  nlinarith only [time',prod,x,y]

lemma Data.ghost {e:Env} (Z:Data e) (x:e.X) {t:ℕ} (live:t≤e.horizon) (i:Fin 9):
    |e.error x t i|≤1/(10*e.B):=by
  have lg:=Z.size.2.2.2.2.1
  have one:1≤e.d:=by linarith only [lg]
  have t':(t:ℝ)≤e.d^8:=(Nat.cast_le.mpr live).trans Z.clock
  have p:=mul_le_mul_of_nonneg_right (show 2≤e.d by linarith only [lg]) (pow_nonneg (zero_le_one.trans one) 8)
  have cap:2*(t:ℝ)≤(e.d^20)^2:=by rw [←pow_mul];nlinarith only [t',p,pow_le_pow_right₀ one (show 9≤20*2 by decide)]
  have tail:=ThermalResolution.tail (one_le_pow₀ one) Z.hot cap
  apply (ghost_bound Z.seed.posB.le _ _ (Z.gram x) _ t i).trans
  norm_num only [Nat.cast_ofNat]
  nlinarith only [mul_nonneg (Nat.cast_nonneg t (α:=ℝ)) (Real.exp_pos (-(e.B*(1/e.d^20)))).le,tail]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
noncomputable section

lemma Data.order {e:Env} (Z:Data e):StrictMono e.f ∧ StrictMono e.F:=by
  have gaps:=fun h=>Dates.gap e.burn e.P e.J h Z.seed.jp Z.seed.pp
  have lp:0<e.L:=Z.seed.lp
  exact ⟨strictMono_nat_of_lt_succ (fun h=>(gaps h).1),next_order (by omega) gaps⟩

lemma Data.fees {e:Env} (Z:Data e) (x:e.X):
    Hardware (e.U x) (e.k x) e.S e.c ∧ Hardware (e.V x) (e.l x) (e.S+1) e.d:=by
  have s:=Z.size.2.2.1
  have d:=Z.size.2.2.2.2.1
  exact ⟨knobs (by linarith only [s]) (by linarith only [Z.seed.big]) _,knobs (by linarith only [s]) (by linarith only [d]) _⟩

lemma stamp_bounds {f:ℕ→ℕ} {C t:ℕ} (K:ℕ) (live:t<f C):
    t≤stamp f C K t ∧ stamp f C K t<edge f K C:=by
  unfold stamp
  split
  · exact ⟨le_rfl,live.trans_le (Nat.le_add_right ..)⟩
  · rename_i hx
    have g:=group (le_of_not_gt hx) live
    have h:=Nat.mul_le_mul_right K (show oldBlock f C t+1≤C from g.1)
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_of_lt_of_le live h⟩

lemma extended_positive {n C:ℕ} {D:Schedule} {w:ℕ→Fin n→ℝ} (f:ℕ→ℕ) (cp:0<C) (jp:0<D.length)
    (src:∀t i,0≤w t i) (active:∀h<C,∀j<D.length,∀b,0≤D.amount h j b)
    (t:ℕ) (i:Fin (n+2)):0≤extended f C D w t i:=by
  unfold extended whereAt
  split
  · dsimp only
    have p:0≤(if t=0 then (1:ℝ)/2 else 0):=by split <;> norm_num
    exact Fin.cases p (fun j=>Fin.cases p (src t) j) i
  · dsimp only
    split
    · dsimp only
      let h:=Nat.findGreatest (fun j=>edge f (2*D.length) j≤t) (C-1)
      have hc:h≤C-1:=Nat.findGreatest_le _
      have a:= active (C-1-h) (by omega) (D.length-1-(t-edge f (2*D.length) h)/2) (by omega)
        (decide ((t-edge f (2*D.length) h)%2=1))
      obtain ⟨p,m⟩:(0≤(if decide ((t-edge f (2*D.length) h)%2=1) then D.amount (C-1-h) (D.length-1-(t-edge f (2*D.length) h)/2) (decide ((t-edge f (2*D.length) h)%2=1)) else 0)) ∧
          0≤(if decide ((t-edge f (2*D.length) h)%2=1) then 0 else D.amount (C-1-h) (D.length-1-(t-edge f (2*D.length) h)/2) (decide ((t-edge f (2*D.length) h)%2=1))) :=by
        split <;> simp_all
      exact Fin.cases p (fun j=>Fin.cases m (fun _=>le_rfl) j) i
    · exact Fin.cases le_rfl (fun j=>Fin.cases le_rfl (src _) j) i

lemma Data.positive {e:Env} (Z:Data e) (x:e.X):
    (∀t i,0≤e.source x t i) ∧ (∀t i,0≤e.seven x t i) :=by
  have W:=tuned Z.seed.scales (e.core x)
  have nn(t i):0≤e.source x t i:=by
    unfold Env.source
    cases (e.W x).calendarMark e.N e.burn t i with
    | half=>norm_num [Model.amount]
    | sat b=>cases b <;> norm_num [Model.amount]
    | gate p=>
      have h:=Model.all_weights W p
      change 0≤(e.W x).weight p
      exact (div_nonneg (mul_nonneg W.bp.le W.positive.le) (by norm_num)).trans h.1
  have cp:0<e.C:=by
    change 0<e.K*(2*e.P)*(2*e.J)
    have k:=Z.seed.kp;have p:=Z.seed.pp;have j:=Z.seed.jp
    change 0<e.J at j
    positivity
  have R:=(Z.both x).first
  have d:0<e.d:=by linarith only [Z.size.2.2.2.2.1]
  exact ⟨nn,extended_positive e.f cp R.positive nn (fun h hc j jc b=>
    (one_div_pos.mpr (pow_pos d _)).le.trans (R.active h hc j jc b).1)⟩

lemma Data.ledger {e:Env} (Z:Data e) (x:e.X):
    (∀h<e.C,(e.D x).weight (e.C-1-h)=cumulative (e.source x) (e.f (h+1))-cumulative (e.source x) (e.f h)) ∧
    (∀h<e.C₂,(e.G x).weight (e.C₂-1-h)=cumulative (e.seven x) (e.F (h+1))-cumulative (e.seven x) (e.F h)):=by
  let D:=e.D x
  have raw(h:ℕ) (hc:h<e.C):D.weight (e.C-1-h)=cumulative (e.source x) (e.f (h+1))-cumulative (e.source x) (e.f h):=by
    have eq (t:ℕ):cumulative (e.source x) t=Dates.cumulative (e.W x) e.N e.burn t:=baseMass ..
    rw [eq,eq]
    change Dates.cumulative (e.W x) e.N e.burn (e.f (e.C-1-(e.C-1-h)+1))-Dates.cumulative (e.W x) e.N e.burn (e.f (e.C-1-(e.C-1-h)))=_
    rw [show e.C-1-(e.C-1-h)=h by omega]
  refine ⟨raw,?_⟩
  intro t tc
  let K:=2*e.L
  let a:=e.C₂-1-t
  have kp:0<K:=by have h:0<e.L:=Z.seed.lp;dsimp only [K];omega
  have ac:a<e.C*K:=by change a<e.C₂;dsimp only [a];omega
  have hc:a/K<e.C:=(Nat.div_lt_iff_lt_mul kp).mpr ac
  have ic:=Nat.mod_lt a kp
  let acct:=StackClock.ledger e.f e.C D (e.source x) Z.order.1 raw
  have p:=acct.payment Z.order.1.monotone hc ic
  dsimp only at p
  change reversePayment e.F e.C₂ (cumulative (e.seven x)) (a/K*K+a%K)=Envelope.fineMass D (a/K) (a%K) at p
  rw [Nat.div_add_mod'] at p
  change reversePayment e.F e.C₂ (cumulative (e.seven x)) a=Envelope.fineMass D (a/K) (a%K) at p
  unfold reversePayment at p
  rw [show e.C₂-1-a=t by dsimp only [a];omega] at p
  exact p.symm

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine
