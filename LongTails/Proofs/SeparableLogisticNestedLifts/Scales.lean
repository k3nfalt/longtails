import LongTails.Proofs.SeparableLogisticNestedLifts.Controls

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
noncomputable section

structure Hardware (U:Tilt) (k S P:ℝ) : Prop where
  price : 1000≤P
  start : 2≤S
  fee : 1/P≤k ∧ k≤101/(100*P)
  plus : 1/(2*S)≤U.plus ∧ U.plus≤1/S
  minus : 1/(2*S)≤U.minus ∧ U.minus≤1/S

def strength (u:Tilt) (k:ℝ):=(1-2*k)*(k*u.plus)+k*u.minus

lemma Hardware.rates {u:Tilt} {k S P:ℝ} (H:Hardware u k S P) :
    0<k ∧ k≤1/4 ∧ 0<u.plus ∧ 0<u.minus ∧ u.mean≤1/S ∧
      1/(2*(P*S))≤strength u k ∧ strength u k≤4/(P*S) ∧
      strength u k≤4*(k*u.plus) ∧ strength u k≤4*(k*u.minus) ∧
      3/4≤u.unit k ∧ u.unit k≤1 := by
  have pp:0<P:=by linarith only [H.price]
  have sp:0<S:=by linarith only [H.start]
  have middle:0<2*S:=by positivity
  have kp:0<k:=(one_div_pos.mpr pp).trans_le H.fee.1
  have unit₀:= (le_div_iff₀ (by positivity:0<100*P)).mp H.fee.2
  have kP:k*P≤2:=by linarith only [unit₀]
  have ku:k≤1/4:=by nlinarith only [kP,mul_le_mul_of_nonneg_left H.price kp.le,kp.le]
  have up:0<u.plus:=(one_div_pos.mpr middle).trans_le H.plus.1
  have um:0<u.minus:=(one_div_pos.mpr middle).trans_le H.minus.1
  have m:u.mean≤1/S:=by dsimp [Tilt.mean];linarith only [H.plus.2,H.minus.2]
  have cheap:k≤2/P:=(le_div_iff₀ pp).mpr kP
  have p:k*u.plus≤2/(P*S):=calc
    _≤(2/P)*(1/S):=mul_le_mul cheap H.plus.2 up.le (by positivity)
    _=2/(P*S):=by ring
  have r:k*u.minus≤2/(P*S):=calc
    _≤(2/P)*(1/S):=mul_le_mul cheap H.minus.2 um.le (by positivity)
    _=2/(P*S):=by ring
  have min':1/(2*(P*S))≤k*u.minus:=calc
    1/(2*(P*S))=(1/P)*(1/(2*S)):=by ring
    _≤_:=mul_le_mul H.fee.1 H.minus.1 (by positivity) kp.le
  have sa:0≤1-2*k:=by linarith only [ku]
  have sb:1-2*k≤1:=by linarith only [kp]
  have mult:=(mul_le_of_le_one_left (mul_nonneg kp.le up.le) sb)
  have c1:u.plus≤2*u.minus:=by linarith only [H.plus.2,H.minus.1,show 2*(1/(2*S))=1/S by ring]
  have c2:u.minus≤2*u.plus:=by linarith only [H.minus.2,H.plus.1,show 2*(1/(2*S))=1/S by ring]
  have D:=distortion up.le um.le kp.le (ku.trans (by norm_num)) m
  have one':1/S≤1/2:=one_div_le_one_div_of_le (by norm_num) H.start
  have one: (1/S)^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ (by positivity) one' 2
  refine ⟨kp,ku,up,um,m,?_,?_,?_,?_,?_,?_⟩
  · exact min'.trans (le_add_of_nonneg_left (mul_nonneg sa (mul_nonneg kp.le up.le)))
  · dsimp only [strength];linarith only [mult,p,r,show 2/(P*S)+2/(P*S)=4/(P*S) by ring]
  · dsimp only [strength];nlinarith only [mult,mul_le_mul_of_nonneg_left c2 kp.le,mul_nonneg kp.le up.le]
  · dsimp only [strength];nlinarith only [mult,mul_le_mul_of_nonneg_left c1 kp.le,mul_nonneg kp.le um.le]
  · nlinarith only [D.2,mul_le_mul_of_nonneg_left one kp.le,ku]
  · linarith only [D.1]

lemma physical_finance {u v:Tilt} {k l S P Q N:ℝ}
    (H:Hardware u k S P) (F:Hardware v l (S+1) Q)
    (np:0<N) (ns:N≤S) (sep:10^12*P≤Q) :
    80*v.mean*strength v l*(1+6*strength u k)≤(1/(10^6*N))*strength u k := by
  let σ:=strength u k
  let γ:=strength v l
  have hp:0<P:=by linarith only [H.price]
  have qp:0<Q:=by linarith only [F.price]
  have sp:0<S:=by linarith only [H.start]
  have sp':0<S+1:=by positivity
  obtain ⟨_,_,_,_,_,L,U,_⟩:=H.rates
  obtain ⟨_,_,vp,vm,M,L',U',_⟩:=F.rates
  have vn:0≤v.mean:=(abs_nonneg _).trans (v.balance vp.le vm.le)
  have sig:0≤σ:=(one_div_pos.mpr (by positivity)).le.trans L
  have gam:0≤γ:=(one_div_pos.mpr (by positivity)).le.trans L'
  have unit:1≤P*S:=one_le_mul_of_one_le_of_one_le (by linarith only [H.price]) (by linarith only [H.start])
  have su:σ≤4:=U.trans (div_le_self (by norm_num) unit)
  have first:80*v.mean*γ*(1+6*σ)≤80*(1/(S+1))*(4/(Q*(S+1)))*25:=by
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left M (by norm_num)) U' gam (by positivity))
      (by linarith only [su]) (by positivity) (by positivity)
  have paid:P*N*S≤P*((S+1)*(S+1)):=by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact mul_le_mul (by linarith only [ns]:N≤S+1) (by linarith:S≤S+1) sp.le sp'.le
  have bill:80*(1/(S+1))*(4/(Q*(S+1)))*25≤(1/(10^6*N))*(1/(2*(P*S))):=by
    field_simp
    nlinarith only [paid,mul_le_mul_of_nonneg_right sep (mul_nonneg sp'.le sp'.le),
      mul_nonneg hp.le (mul_nonneg sp'.le sp'.le)]
  exact (first.trans bill).trans (mul_le_mul_of_nonneg_left L (by positivity))

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
noncomputable section

lemma strength_price {u:Tilt} {k S c P:ℝ} (H:Hardware u k S c) (start:4≤S)
    (top:c≤P) (supply:S≤P) :
    1/P^3≤strength u k ∧ 216*strength u k≤1/4 := by
  have Pp:0<P:=by linarith only [top,H.price]
  have cp:0<c:=by linarith only [H.price]
  have sp:0<S:=by linarith only [start]
  obtain ⟨_,_,_,_,_,lo,hi,_⟩:=H.rates
  have p:2≤P:=by linarith only [top,H.price]
  have cS:=mul_le_mul top supply sp.le Pp.le
  have up:2*(c*S)≤P^3:=by nlinarith only [cS,mul_le_mul_of_nonneg_right p (sq_nonneg P)]
  have lowc:4000≤c*S:=by nlinarith only [mul_le_mul H.price start (by norm_num : (0:ℝ)≤4) cp.le]
  have lim:4/(c*S)≤1/1000:=by apply (div_le_iff₀ (mul_pos cp sp)).mpr;linarith only [lowc]
  exact ⟨(one_div_le_one_div_of_le (by positivity) up).trans lo,by linarith only [hi,lim]⟩

lemma transfer {D:Schedule} {α:ℝ} {C:ℕ} (A:Variable D α C) {P:ℝ} (big:10^6≤P)
    (g:1/P^3≤gain D ∧ 216*gain D≤1/4)
    (m:ℕ) (base:∀h<C,1/P^m≤D.weight h) (cap:∀h<C,D.weight h≤32)
    (endBound:∀h<C,Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h)) {h j:ℕ}
    (hc:h<C) (jc:j<D.length) (side:Bool) :
    1/P^(m+4)≤D.amount h j side ∧ D.amount h j side≤1/4 := by
  have pp:0<P:=by linarith only [big]
  have hm:0<1/P^m:=one_div_pos.mpr (pow_pos pp m)
  have profile':1/P^m≤profile D h:=(base h hc).trans (le_add_of_nonneg_left (A.hist h hc.le))
  have low:=mul_le_mul g.1 profile' hm.le A.gn
  have G:gain D*profile D h/8192≤D.amount h j side:=A.receipt hc jc side
  have U:=A.amount_upper hc jc (endBound h hc) side
  have M:profile D h≤36:=by
    change Envelope.history (carry D) D.weight h+D.weight h≤36
    linarith only [short_history A cap h hc.le,cap h hc]
  constructor
  · apply le_trans _ G
    calc
      1/P^(m+4)=(1/P^3*(1/P^m))/P:=by rw [pow_add];field_simp
      _≤(1/P^3*(1/P^m))/8192:=div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [big])
      _≤_:=div_le_div_of_nonneg_right low (by norm_num)
  · nlinarith only [U,g.2,mul_le_mul_of_nonneg_left M A.gn]

lemma thermal_width {D:Schedule} {α:ℝ} {C:ℕ} (A:Variable D α C) {P:ℝ} (big:10^6≤P)
    (gain':1/P^3≤gain D) (knob:1/P^2≤α) {h:ℕ} (hc:h<C)
    (m:ℕ) (mp:m≤10) (base:1/P^m≤D.weight h) : 4/P^20≤width D α h := by
  have pp:0<P:=by linarith only [big]
  have p1:1≤P:=by linarith only [big]
  have prof:1/P^m≤profile D h:=base.trans (le_add_of_nonneg_left (A.hist h hc.le))
  have low:=mul_le_mul gain' prof (by positivity) A.gn
  have target:=mul_le_mul knob low (by positivity) A.tiny.1
  change 1/P^2*(1/P^3*(1/P^m))≤width D α h at target
  apply le_trans _ target
  have Pm:=pow_le_pow_right₀ p1 (show m+5≤19 by omega)
  have gap:=mul_le_mul_of_nonneg_left (show (4:ℝ)≤P by linarith only [big]) (pow_nonneg pp.le 19)
  calc
    4/P^20≤1/P^(m+5):=by
      rw [div_le_div_iff₀ (pow_pos pp 20) (pow_pos pp (m+5)),pow_succ P 19]
      linarith only [Pm,gap]
    _=1/P^2*(1/P^3*(1/P^m)):=by rw [pow_add];field_simp

lemma normalized_knob {P N:ℝ} (big:10^6≤P) (np:0<N) (cheap:N≤P) : 1/P^2≤1/(10^6*N) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [mul_le_mul big cheap np.le (show (0:ℝ)≤P by linarith only [big])]

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
noncomputable section

def flat (D:Schedule) (i:ℕ) := fineMass D (i/(2*D.length)) (i%(2*D.length))

lemma flatAt (D:Schedule) {i:ℕ} (h:ℕ) (ic:i<2*D.length) :
    flat D (h*(2*D.length)+i)=fineMass D h i :=by
  unfold flat
  rw [digit h _ i ic,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt ic]

structure Ready (D:Schedule) (α P:ℝ) (C m:ℕ) : Prop where
  windows : Variable D α C
  positive : 0<D.length
  bound : ∀h<C,Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h)
  active : ∀h<C,∀i<D.length,∀side,D.amount h i side∈Set.Icc (1/P^(m+4)) (1/4)
  width : ∀h<C,4/P^20≤Envelope.width D α h
  origin : (D.stop C).p∈Set.Icc 0 D.plus ∧ (D.stop C).m∈Set.Icc 0 D.minus
  income : ∀h<C,D.weight h≤32

lemma prepared {N:ℕ} {u:Tilt} {k S c P:ℝ} (H:Hardware u k S c) (n:1000≤N)
    (age:(N:ℝ)≤P) (price:P≤(N:ℝ)^6) (large:10^6≤P) (start:4≤S) (top:c≤P) (supply:S≤P)
    {C m:ℕ} (depth:m≤10) (w:ℕ→ℝ) (low:∀h<C,1/P^m≤w h) (high:∀h<C,w h≤32)
    (knob:ℕ→ℕ→Bool→ℝ) (unit:∀h<C,∀j b,knob h j b∈Set.Icc 0 1) :
    let α:=1/(10^6*(N:ℝ))
    let D:=weighted w u k α (sweepLength c) knob
    Ready D α P C m := by
  intro α D
  have pp:0<P:=by linarith only [large]
  have cp:0<c:=by linarith only [H.price]
  have sp:0<S:=by linarith only [start]
  obtain ⟨kp,ku,up,um,_,_,_,b1,b2,_⟩:=H.rates
  have lock:1≤c*k ∧ c*k≤101/100:=by
    have x:=(div_le_iff₀ cp).mp H.fee.1
    have v:=(le_div_iff₀ (show 0<100*c by positivity)).mp H.fee.2
    constructor <;> nlinarith only [x,v]
  have d:= (lengthWindow H.price kp lock).2
  have ρp:0≤carry D:=pow_nonneg (sq_nonneg _) _
  change 1/2048≤carry D ∧ carry D≤1/1024 at d
  obtain ⟨αpos,αup,decay,discard⟩:=window_scales n ρp d.2 d.1 pp price
  have mn:u.minus≤2*u.plus:=by linarith only [H.minus.2,H.plus.1,show 2*(1/(2*S))=1/S by ring]
  have A:Variable D α C:=weighted_variable kp.le ku up.le um.le mn ⟨αpos.le,αup⟩ d
    (fun h hc=>(one_div_pos.mpr (pow_pos pp m)).le.trans (low h hc)) unit
  have len:0<D.length:=Nat.ceil_pos.mpr (by positivity)
  have small:1/P^10≤1/P^m:=one_div_le_one_div_of_le (pow_pos pp m) (pow_le_pow_right₀ (by linarith only [large]) depth)
  have top' (h:ℕ) (hc:h<C):Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h):=
    A.end_upper (by norm_num : (0:ℝ)≤32) (fun t ht=>small.trans (low t ht)) high N discard decay hc
  have g:=strength_price H start top supply
  have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have normal:=normalized_knob large np age
  exact ⟨A,len,top',fun h hc j jc b=>transfer A large g m low high top' hc jc b,
    fun h hc=>thermal_width A large g.1 normal hc m depth (low h hc),
    landing_box A len high top' ⟨b1,b2⟩,high⟩

lemma Ready.next_low {D:Schedule} {α P:ℝ} {C m:ℕ} (R:Ready D α P C m) {i:ℕ} (ic:i<C*(2*D.length)) :
    1/P^(m+4)≤flat D i :=by
  have pos:0<2*D.length:=by have:=R.positive;omega
  have h:i/(2*D.length)<C:=(Nat.div_lt_iff_lt_mul pos).mpr ic
  have j:=Nat.mod_lt i pos
  have paid:=(R.active _ h _ (show (i%(2*D.length))/2<D.length by omega) (decide ((i%(2*D.length))%2=0))).1
  dsimp only [flat,fineMass]
  split <;> linarith only [paid,R.windows.pos _ h]

lemma Ready.next_high {D:Schedule} {α P W:ℝ} {C m:ℕ} (R:Ready D α P C m)
    (wp:0≤W) (cap:∀h<C,D.weight h≤W) {i:ℕ} (ic:i<C*(2*D.length)) :
    flat D i≤W+1/4 :=by
  have pos:0<2*D.length:=by have:=R.positive;omega
  have h:i/(2*D.length)<C:=(Nat.div_lt_iff_lt_mul pos).mpr ic
  have j:=Nat.mod_lt i pos
  have paid:=(R.active _ h _ (show (i%(2*D.length))/2<D.length by omega) (decide ((i%(2*D.length))%2=0))).2
  dsimp only [flat,fineMass]
  split <;> linarith only [paid,cap _ h,wp]

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock
