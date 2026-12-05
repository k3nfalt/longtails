import LongTails.Proofs.SeparableLogisticTower.Prices

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def drop (J:ℕ→ℕ) (j:ℕ):=J (j+1)

def Program.tail {n:ℕ} (A:Program n):Program (n+2) where
  C:=A.C*(2*A.J 0)
  f:=StackClock.next A.f (2*A.J 0)
  J:=drop A.J
  D:=fun j=>A.D (j+1)
  w:=extended A.f A.C (A.D 0) A.w
  k:=fun j=>A.k (j+1)
  u:=fun j=>A.u (j+1)
  q:=fun j=>A.q (j+1)
  s:=fun j=>A.s (j+1)

lemma drop_blocks (C:ℕ) (J:ℕ→ℕ) (r:ℕ):blocks (C*(2*J 0)) (drop J) r=blocks C J (r+1):=by
  induction r with
  | zero=>rfl
  | succ r ih=>change _*(2*J (r+1))=_*(2*J (r+1));rw [ih]

variable {n r m:ℕ} {A:Program n} {N P:ℝ}

lemma Feasible.tail (F:Feasible A N P m (r+1)):
    Feasible A.tail N P (m+4) r:=by
  have jp:=F.length (show 0<r+1 by omega)
  refine ⟨F.positive,F.price,Nat.mul_pos F.groups (by omega),
    ordered F.order A.J 1,F.nonneg (show 1≤r+1 by omega),?_,
    (fun j h=>F.len (j+1) (by omega)),(fun j h=>F.gain (j+1) (by omega)),(fun j h=>F.cells (j+1) (by omega)),
    (fun j h=>F.clock (j+1) (by omega)),(fun j h=>F.rise (j+1) (by omega)),(fun j h=>F.margin (j+1) (by omega)),?_,?_⟩
  · intro pos
    exact billing F.order (F.ledger (by omega)) 1 (fun j h=>F.len j (by omega)) (fun j h=>F.length (by omega))
        (fun j h=>F.load j (by omega))
  · intro j jc
    change Funded (A.D (j+1)) _ _ (blocks (A.C*(2*A.J 0)) (drop A.J) j) _
    rw [drop_blocks,show m+4+4*j=m+4*(j+1) by omega]
    exact F.funds _ (by omega)
  · intro j jc h hc
    change h<blocks (A.C*(2*A.J 0)) (drop A.J) (j+1) at hc
    rw [drop_blocks] at hc
    exact F.load (j+1) (by omega) h hc

lemma birth {f:ℕ→ℕ} {C J h j:ℕ} (M:StrictMono f) (hc:h<C) (jc:j<J) (b:Bool):
    let t:=Nine.properDate f C J h j b
    let F:=StackClock.next f (2*J)
    let K:=2*J
    F 0≤t ∧ t<F (C*K) ∧ C*K-1-oldBlock F (C*K) t=h*K+Nine.digitOf j b:=by
  intro t F K
  let a:=(C-1-h)*K+(K-1-Nine.digitOf j b)
  have d:=Nine.digitOf_spec jc b
  have dr:=Nine.reflected jc b
  have eq:F a=t:=locate f (C-1-h) dr.1
  have rev:C*K-1-(h*K+Nine.digitOf j b)=a:=Nine.reverse_address hc d.1
  have fit:h*K+Nine.digitOf j b<C*K:=by
    have u:=Nat.mul_le_mul_right K hc
    rw [Nat.succ_mul] at u
    have d':Nine.digitOf j b<K:=d.1
    omega
  have ac:a<C*K:=by omega
  have FM:=ordered M (fun _=>J) 1
  change StrictMono F at FM
  have lo:=FM.monotone (Nat.zero_le a)
  have hi:=FM ac
  rw [←eq]
  refine ⟨lo,hi,?_⟩
  rw [Nine.index_of_group FM ac (le_refl _) (FM (Nat.lt_succ_self a))]
  omega

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

variable {n r m:ℕ} {A:Program n} {N P:ℝ}

lemma Feasible.birth_signal (F:Feasible A N P m (r+1)) {h j:ℕ} (hc:h<A.C) (jc:j<(A.D 0).length)
    (b:Bool) (pos:0<r):
    let t:=Nine.properDate A.f A.C (A.D 0).length h j b
    10^8*atSignal A.tail t 0≤signal (A.D 0) h:=by
  intro t
  have l:=F.len 0 (by omega)
  have d:=Nine.digitOf_spec jc b
  have spot:=birth F.order hc jc b
  change _ ∧ _ ∧ A.C*(2*(A.D 0).length)-1-oldBlock _ _ t=h*(2*(A.D 0).length)+Nine.digitOf j b at spot
  have hi:=spot.2.2
  change 10^8*signal (A.D 1) (A.C*(2*A.J 0)-1-oldBlock (StackClock.next A.f (2*A.J 0)) (A.C*(2*A.J 0)) t)≤_
  rw [←l,hi]
  let R:=F.funds 0 (by omega)
  have W:Variable (A.D 1) (1/(10^6*N)) (A.C*(2*(A.D 0).length)):=by
    rw [l];exact (F.funds 1 (by omega)).windows
  have H:=F.cells 1 (by omega)
  rw [F.rise 0 (by omega)] at H
  have eq(v:ℕ)(vc:v<A.C)(i:ℕ)(ic:i<2*(A.D 0).length):
      (A.D 1).weight (v*(2*(A.D 0).length)+i)=fineMass (A.D 0) v i:=by
    have bound:=Nat.mul_le_mul_right (2*(A.D 0).length) vc
    rw [Nat.succ_mul] at bound
    have cc:v*(2*(A.D 0).length)+i<blocks A.C A.J 1:=by change _<A.C*(2*A.J 0);rw [←l];omega
    rw [F.load 0 (by omega) _ cc,flatAt _ v ic]
  exact shrink R.windows W R.positive R.bound eq (F.cells 0 (by omega)) H (F.margin 0 (by omega))
    (F.gain 0 (by omega)) (F.gain 1 (by omega)) hc d.1

lemma Feasible.birth_target (F:Feasible A N P m (r+1)) (large:4≤P) {h j:ℕ}
    (hc:h<A.C) (jc:j<(A.D 0).length) (b:Bool) {B H e:ℝ}
    (temp:P^(m+6)≤H) (hot:ThermalResolution.heat H≤B) (ghost:|e|≤1/(10*B)):
    let t:=Nine.properDate A.f A.C (A.D 0).length h j b
    let θ:=width (A.D 0) (1/(10^6*N)) h
    let w:=(A.D 0).amount h j b
    let x:=(SeparableLogisticBoxInverse.odds w/B-e-drift A.tail t r)/(multiplier A.tail r*θ)
    x∈Set.Icc 0 1 ∧ compose (fun v=>(A.tail.u v).unit (A.tail.k v))
        (shift A.tail.C A.tail.f A.tail.J A.tail.D A.tail.w A.tail.u A.tail.k t)
        (θ*x) r+e=SeparableLogisticBoxInverse.odds w/B:=by
  intro t θ w x
  have R:=F.funds 0 (by omega)
  have p1:1≤P:=by linarith only [large]
  have small:P^(m+4)≤H:=(pow_le_pow_right₀ p1 (show m+4≤m+6 by omega)).trans temp
  have hp:4≤H:=large.trans ((show P≤P^(m+4) by simpa only [pow_one] using pow_le_pow_right₀ p1 (show 1≤m+4 by omega)).trans small)
  have dose:1/H≤w ∧ w≤1/4:=by
    have hit:=R.active h hc j jc b
    exact ⟨(one_div_le_one_div_of_le (pow_pos F.price _) small).trans hit.1,hit.2⟩
  have floor:4/H≤θ:=(div_le_div_of_nonneg_left (by norm_num) (pow_pos F.price _) temp).trans (R.width h hc)
  have at':=birth F.order hc jc b
  have F0:A.tail.f=StackClock.next A.f (2*(A.D 0).length):=by rw [F.len 0 (by omega)];rfl
  have C0:A.tail.C=A.C*(2*(A.D 0).length):=by rw [F.len 0 (by omega)];rfl
  have first:A.tail.f 0≤t:=F0 ▸ at'.1
  have tc:t<A.tail.f A.tail.C:=by rw [F0,C0];exact at'.2.1
  exact F.tail.native_target first tc (mul_nonneg R.windows.gn (R.windows.pf h hc))
    (fun pos=>F.birth_signal hc jc b pos) hot hp dose ghost floor

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def Program.suffix {n:ℕ} (A:Program n) (b:ℕ):Program (countRows n b) where
  C:=blocks A.C A.J b
  f:=clock A.f A.J b
  J:=fun j=>A.J (b+j)
  D:=fun j=>A.D (b+j)
  w:=weights A.C A.f A.J A.D A.w b
  u:=fun j=>A.u (b+j)
  k:=fun j=>A.k (b+j)
  q:=fun j=>A.q (b+j)
  s:=fun j=>A.s (b+j)

lemma blocks_add (C:ℕ) (J:ℕ→ℕ) (b d:ℕ):
    blocks (blocks C J b) (fun j=>J (b+j)) d=blocks C J (b+d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>change _*(2*J (b+d))=_*(2*J (b+d));rw [ih];rfl

lemma clock_add (f J:ℕ→ℕ) (b d:ℕ):
    clock (clock f J b) (fun j=>J (b+j)) d=clock f J (b+d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>change StackClock.next _ (2*J (b+d))=StackClock.next _ (2*J (b+d));rw [ih];rfl

lemma Feasible.suffix {n r m:ℕ} {A:Program n} {N P:ℝ} (F:Feasible A N P m r) {b d:ℕ} (bd:b+d≤r):
    Feasible (A.suffix b) N P (m+4*b) d:=by
  have cp(j:ℕ)(jc:j≤r):0<blocks A.C A.J j:=by
    induction j with
    | zero=>exact F.groups
    | succ j ih=>exact Nat.mul_pos (ih (by omega)) (by have:=F.length (j:=j) (by omega);omega)
  refine ⟨F.positive,F.price,cp b (by omega),ordered F.order _ _,F.nonneg (by omega),?_,
    (fun j h=>F.len (b+j) (by omega)),(fun j h=>F.gain (b+j) (by omega)),(fun j h=>F.cells (b+j) (by omega)),
    (fun j h=>F.clock (b+j) (by omega)),(fun j h=>F.rise (b+j) (by omega)),(fun j h=>F.margin (b+j) (by omega)),?_,?_⟩
  · intro pos
    exact billing F.order (F.ledger (by omega)) b (fun j h=>F.len j (by omega)) (fun j h=>F.length (by omega))
      (fun j h=>F.load j (by omega))
  · intro j h
    change Funded (A.D (b+j)) _ _ (blocks (blocks A.C A.J b) (fun i=>A.J (b+i)) j) _
    rw [blocks_add,show m+4*b+4*j=m+4*(b+j) by omega]
    exact F.funds _ (by omega)
  · intro j h i ib
    change i<blocks (blocks A.C A.J b) (fun i=>A.J (b+i)) (j+1) at ib
    rw [blocks_add] at ib
    exact F.load (b+j) (by omega) i ib

lemma rows_formula (n r:ℕ):countRows n r=n+2*r:=by
  induction r with
  | zero=>simp [countRows]
  | succ r ih=>rw [countRows,ih];omega

lemma rows_add (n b d:ℕ):countRows (countRows n b) d=countRows n (b+d):=by
  simp only [rows_formula];omega

lemma index_number {n:ℕ} (i:Fin n) (d:ℕ):(index i d).val=i.val+2*d:=by
  induction d with
  | zero=>simp [index]
  | succ d ih=>change (index i d).val+1+1=i.val+2*(d+1);omega

lemma cast_ext {n v:ℕ} (E:n=v) (w:ℕ→Fin v→ℝ) (D:Schedule) (f:ℕ→ℕ) (C t:ℕ) (i:Fin (n+2)):
    extended f C D (fun t j=>w t (Fin.cast E j)) t i=extended f C D w t (Fin.cast (congrArg (fun a:ℕ=>a+2) E) i):=by
  subst v;rfl

lemma suffix_weights {n:ℕ} (A:Program n) (b d t:ℕ) (i:Fin (countRows (countRows n b) d)):
    weights (A.suffix b).C (A.suffix b).f (A.suffix b).J (A.suffix b).D (A.suffix b).w d t i=
    weights A.C A.f A.J A.D A.w (b+d) t (Fin.cast (rows_add n b d) i):=by
  induction d generalizing t with
  | zero=>rfl
  | succ d ih=>
    simp only [weights,Program.suffix,clock_add,blocks_add,Nat.add_succ]
    have inner:weights (blocks A.C A.J b) (clock A.f A.J b) (fun j=>A.J (b+j)) (fun j=>A.D (b+j))
        (weights A.C A.f A.J A.D A.w b) d=fun t j=>weights A.C A.f A.J A.D A.w (b+d) t (Fin.cast (rows_add n b d) j):=by
      funext t j;exact ih t j
    rw [inner]
    exact cast_ext (rows_add n b d) _ _ _ _ t i

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

variable {n r m:ℕ} {A:Program n} {N P:ℝ}

lemma Feasible.seed_drift (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C)
    {Q:ℝ} (qp:0<Q) (reserve:0<r→10^6*Q≤N*A.q 0*A.s 0):
    -(1/(8*Q))≤drift A t r ∧ drift A t r≤0:=by
  by_cases z:r=0
  · subst r;change -(1/(8*Q))≤0 ∧ (0:ℝ)≤0;exact ⟨neg_nonpos.mpr (by positivity),le_rfl⟩
  have pos:0<r:=by omega
  let h:=address A.C A.f A.J t 0
  let D:=A.D 0
  let R:=F.funds 0 pos
  have hc:h<blocks A.C A.J 0:=F.address_live first tc (Nat.zero_le _)
  have s:0≤atSignal A t 0:=mul_nonneg R.windows.gn (R.windows.pf _ hc)
  have cap:profile D h≤36:=by
    change history (carry D) D.weight h+D.weight h≤36
    linarith only [short_history R.windows R.income h hc.le,R.income h hc]
  have H:=F.cells 0 pos
  have pp:0<A.q 0:=by linarith only [H.price]
  have sp:0<A.s 0:=by linarith only [H.start]
  have size:atSignal A t 0≤144/(A.q 0*A.s 0):=by
    change Envelope.gain D*profile D h≤_
    have g:Envelope.gain D≤4/(A.q 0*A.s 0):=(F.gain 0 pos).le.trans H.rates.2.2.2.2.2.2.1
    nlinarith only [mul_le_mul_of_nonneg_left cap R.windows.gn,g,show 144/(A.q 0*A.s 0)=36*(4/(A.q 0*A.s 0)) by ring]
  have charge:=F.shift_bound first tc (s:=10^8*atSignal A t 0) (by positivity) (fun _=>le_rfl)
  rw [abs_of_nonpos charge.1] at charge
  have budget:1/(10^6*N)*(10^8*(144/(A.q 0*A.s 0)))≤1/(8*Q):=by
    have np:=F.positive
    field_simp
    nlinarith only [reserve pos,qp]
  have spread:=mul_le_mul_of_nonneg_left size (show 0≤1/(10^6*N)*10^8 by positivity [F.positive])
  exact ⟨by nlinarith only [charge.2,budget,spread,charge.1],charge.1⟩

lemma Feasible.seed_target (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C)
    {Q H B w e:ℝ} (qp:0<Q) (reserve:0<r→10^6*Q≤N*A.q 0*A.s 0)
    (hp:4≤H) (hot:ThermalResolution.heat H≤B) (dose:1/H≤w ∧ w≤3/4)
    (scale:8*Q≤H) (ghost:|e|≤1/(10*B)):
    let x:=(SeparableLogisticBoxInverse.odds w/B-e-drift A t r)/(multiplier A r)
    |x|≤1/Q ∧ (w≤1/4→0≤x) ∧
      compose (fun j=>(A.u j).unit (A.k j)) (shift A.C A.f A.J A.D A.w A.u A.k t) x r+e=
        SeparableLogisticBoxInverse.odds w/B:=by
  intro x
  have v:1/2≤multiplier A r:=by linarith only [F.retention.1]
  have fit:=tiltTarget hp hot dose.1 dose.2 ghost qp scale (F.seed_drift first tc qp reserve) v
  refine ⟨fit.1,fit.2.1,?_⟩;rw [compose_affine];exact fit.2.2

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
