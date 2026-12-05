import LongTails.Proofs.SeparableLogisticTower.Continuity

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section
variable {I:Type} {L:Layout I} {n r m:ℕ} {A:Program n} {N P H:ℝ}

def resolutionAt (a:ℝ) (q S:ℕ→ℝ):ℕ→ℝ
| 0=>a
| j+1=>resolutionAt a q S j*(16384*q j*S j)

lemma Feasible.cost_pos (F:Feasible A N P m r) {a:ℝ} (ap:0<a) (j:ℕ) (jr:j≤r):
    0<resolutionAt a A.q A.s j:=by
  induction j with
  | zero=>exact ap
  | succ j ih=>
    have H:=F.cells j jr
    have p:0<A.q j:=by linarith only [H.price]
    have s:0<A.s j:=by linarith only [H.start]
    exact mul_pos (ih (by omega)) (by positivity)

lemma Feasible.cost_step (F:Feasible A N P m r) {a:ℝ} (ap:0<a) {l:ℕ} (lr:l<r)
    (seed:∀h<blocks A.C A.J l,1/resolutionAt a A.q A.s l≤(A.D l).weight h)
    {h j:ℕ} (hc:h<blocks A.C A.J l) (jc:j<(A.D l).length) (b:Bool):
    1/resolutionAt a A.q A.s (l+1)≤(A.D l).amount h j b ∧
      8192/(10^6*N*resolutionAt a A.q A.s (l+1))≤width (A.D l) (1/(10^6*N)) h:=by
  let R:=F.funds l lr
  let H:=F.cells l lr
  have qp:0<A.q l:=by linarith only [H.price]
  have sp:0<A.s l:=by linarith only [H.start]
  have cp:=F.cost_pos ap l lr.le
  have bill:1/resolutionAt a A.q A.s l≤profile (A.D l) h:=(seed h hc).trans (le_add_of_nonneg_left (R.windows.hist h hc.le))
  have low:1/(2*(A.q l*A.s l))≤Envelope.gain (A.D l):=(F.gain l lr).symm ▸ H.rates.2.2.2.2.2.1
  have raw:=mul_le_mul low bill (one_div_pos.mpr cp).le R.windows.gn
  have receipt:=R.windows.receipt hc jc b
  have ca:1/resolutionAt a A.q A.s (l+1)=(1/(2*(A.q l*A.s l))*(1/resolutionAt a A.q A.s l))/8192:=by
    rw [resolutionAt];ring
  have np:=F.positive
  have cb:8192/(10^6*N*resolutionAt a A.q A.s (l+1))=1/(10^6*N)*(1/(2*(A.q l*A.s l))*(1/resolutionAt a A.q A.s l)):=by
    rw [resolutionAt];ring
  refine ⟨ca.le.trans ((div_le_div_of_nonneg_right raw (by norm_num)).trans receipt),?_⟩
  exact cb.le.trans (mul_le_mul_of_nonneg_left raw (by positivity))

lemma Feasible.cost_income (F:Feasible A N P m r) {a:ℝ} (ap:0<a)
    (seed:0<r→∀h<A.C,1/a≤(A.D 0).weight h) {l:ℕ} (lr:l<r):
    ∀h<blocks A.C A.J l,1/resolutionAt a A.q A.s l≤(A.D l).weight h:=by
  induction l with
  | zero=>exact seed lr
  | succ l ih=>
    intro h hc
    let D:=A.D l
    have J:=F.len l (by omega)
    have jp:=F.length (show l<r by omega)
    change h<blocks A.C A.J l*(2*A.J l) at hc
    rw [←J] at hc
    have k:0<2*D.length:=by change 0<2*(A.D l).length;omega
    let v:=h/(2*D.length)
    let i:=h%(2*D.length)
    have vr:v<blocks A.C A.J l:=(Nat.div_lt_iff_lt_mul k).mpr hc
    have row:i/2<D.length:=by have h':i<2*D.length:=Nat.mod_lt _ k;omega
    have c:=F.cost_step ap (show l<r by omega) (ih (by omega)) vr row (decide (i%2=0))
    have pay:=F.load l lr h (by change h<blocks A.C A.J l*(2*A.J l);rwa [←J])
    rw [pay]
    change _≤fineMass D v i
    dsimp only [fineMass]
    split <;> linarith only [c.1,(F.funds l (by omega)).windows.pos v vr]

lemma Physical.previous_charge (Z:Physical L) {l:ℕ} (lr:l+1<L.r):
    16384*L.q l*L.sj l≤L.P^2:=by
  have q:=Z.sched l (by omega)
  have upper:16384*L.q l≤L.P:=by linarith only [q.1,Z.sep l lr,(Z.sched (l+1) lr).2.1]
  have s:0≤L.sj l:=by dsimp only [Layout.sj]; linarith only [Z.base,Nat.cast_nonneg l (α:=ℝ)]
  simpa only [sq] using mul_le_mul upper q.2.2 s (by linarith only [Z.price])

lemma Physical.prefix_charge (Z:Physical L) {l:ℕ} (lr:l<L.r) (m:ℕ):
    resolutionAt (L.P^m) L.q L.sj l≤L.P^(m+2*l):=by
  induction l with
  | zero=>simp [resolutionAt]
  | succ l ih=>
    rw [resolutionAt,show m+2*(l+1)=m+2*l+2 by omega,pow_add]
    have q:=Z.sched l (by omega)
    have s:0≤L.sj l:=by dsimp only [Layout.sj];linarith only [Z.base,Nat.cast_nonneg l (α:=ℝ)]
    have p:0≤L.P:=by linarith only [Z.price]
    have charge:0≤16384*L.q l*L.sj l:=by exact mul_nonneg (mul_nonneg (by norm_num) (by linarith only [q.1])) s
    exact mul_le_mul (ih (by omega)) (Z.previous_charge lr) charge (pow_nonneg p _)

lemma Physical.last_charge (Z:Physical L) {l:ℕ} (lr:l<L.r) (m:ℕ):
    resolutionAt (L.P^m) L.q L.sj (l+1)≤16384*L.P^(m+2*L.r):=by
  have q:=Z.sched l lr
  have p:1≤L.P:=by linarith only [Z.price]
  have s:0≤L.sj l:=by dsimp only [Layout.sj];linarith only [Z.base,Nat.cast_nonneg l (α:=ℝ)]
  have qp:0≤L.q l:=by linarith only [q.1]
  have factor:=mul_le_mul_of_nonneg_left (mul_le_mul q.2.1 q.2.2 s (zero_le_one.trans p)) (by norm_num:(0:ℝ)≤16384)
  have step:=mul_le_mul (Z.prefix_charge lr m) (show 16384*L.q l*L.sj l≤16384*L.P^2 by nlinarith only [factor])
    (show 0≤16384*L.q l*L.sj l by positivity) (pow_nonneg (zero_le_one.trans p) _)
  have expo:=pow_le_pow_right₀ p (show m+2*l+2≤m+2*L.r by omega)
  rw [pow_add L.P (m+2*l) 2] at expo
  rw [resolutionAt]
  linarith only [step,mul_le_mul_of_nonneg_left expo (by norm_num:(0:ℝ)≤16384)]

lemma thermal_floors (large:10^6≤P) (np:0<N) (np':N≤P)
    (hot:100000*P^(4+2*r)≤H):
    let R:=16384*P^(2+2*r)
    4≤H ∧ 3/H≤1/(2*P^2)*(1/R) ∧ 1/H≤1/R ∧ 4/H≤8192/(10^6*N*R):=by
  intro R
  have p:1≤P:=by linarith only [large]
  have pp:0<P:=zero_lt_one.trans_le p
  have id:P^(4+2*r)=P^(2+2*r)*P^2:=by rw [←pow_add];congr 1; omega
  have rp:0<R:=mul_pos (by norm_num) (pow_pos pp _)
  have one:1≤P^(2+2*r):=one_le_pow₀ p
  have high:100000*P^(2+2*r)*P^2≤H:=by rwa [id,←mul_assoc] at hot
  have h:4≤H:=by linarith only [hot,one_le_pow₀ (n:=4+2*r) p]
  have hp:0<H:=by linarith only [h]
  have hs:6*P^2*R≤H:=by dsimp only [R];nlinarith only [high,mul_nonneg (zero_le_one.trans one) (sq_nonneg P)]
  have p2:1≤P^2:=one_le_pow₀ p
  have rh:R≤H:=by nlinarith only [hs,mul_le_mul_of_nonneg_right p2 rp.le,rp]
  refine ⟨h,?_,one_div_le_one_div_of_le rp rh,?_⟩
  · have id':1/(2*P^2)*(1/R)=1/(2*P^2*R):=by ring
    rw [id']
    exact (div_le_div_iff₀ hp (mul_pos (mul_pos (by norm_num:(0:ℝ)<2) (sq_pos_of_pos pp)) rp)).mpr (by nlinarith only [hs])
  · apply (div_le_div_iff₀ hp (mul_pos (mul_pos (by norm_num) np) rp)).mpr
    have q:N≤P^2/10^6:=by nlinarith only [np',mul_le_mul_of_nonneg_right large pp.le]
    nlinarith only [hs,mul_le_mul_of_nonneg_right q rp.le,rp]

lemma thermal_count {n t:ℕ} (large:5≤P) (heat:100000*P^(4+2*r)≤H) (rows:(n:ℝ)≤P) (time:(t:ℝ)≤P^(6+2*r)):
    (t:ℝ)*(countRows n r:ℝ)≤H^2:=by
  have one:1≤P:=by linarith only [large]
  have count(r':ℕ):(n:ℝ)+2*(r':ℝ)≤P^(r'+1):=by
    induction r' with
    | zero=>simpa only [Nat.cast_zero,Nat.zero_add,mul_zero,add_zero,pow_one] using rows
    | succ i ih=>
      have p:1≤P^(i+1):=one_le_pow₀ one
      rw [Nat.cast_succ,pow_succ P (i+1)]
      nlinarith only [ih,p,mul_le_mul_of_nonneg_left large (pow_nonneg (zero_le_one.trans one) (i+1))]
  have exp:P^(6+2*r)*P^(r+1)≤(P^(4+2*r))^2:=by
    rw [←pow_add,←pow_mul];exact pow_le_pow_right₀ one (by omega)
  have clock:(countRows n r:ℝ)≤P^(r+1):=by rw [rows_formula];push_cast;exact count r
  have zp:=pow_nonneg (zero_le_one.trans one) (4+2*r)
  exact (mul_le_mul time clock (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans one) _)).trans
    (exp.trans (pow_le_pow_left₀ zp (by linarith only [heat,zp]) 2))

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
