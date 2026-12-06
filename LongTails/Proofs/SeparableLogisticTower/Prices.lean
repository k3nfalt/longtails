import LongTails.Proofs.SeparableLogisticTower.Chronology
import LongTails.Proofs.SeparableLogisticNestedLifts.Continuity

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def design (w:ℕ→ℝ) (u:ℕ→Tilt) (k q:ℕ→ℝ) (α:ℝ) (dial:ℕ→ℕ→ℕ→Bool→ℝ):ℕ→Schedule
| 0=>weighted w (u 0) (k 0) α (sweepLength (q 0)) (dial 0)
| r+1=>weighted (flat (design w u k q α dial r)) (u (r+1)) (k (r+1)) α (sweepLength (q (r+1))) (dial (r+1))

lemma design_len (w u k q α dial) (r:ℕ):(design w u k q α dial r).length=sweepLength (q r):=by
  cases r <;> rfl

lemma design_gain (w u k q α dial) (r:ℕ):gain (design w u k q α dial r)=strength (u r) (k r):=by
  cases r <;> rfl

lemma funded {C N m:ℕ} {P:ℝ} (w:ℕ→ℝ) (u:ℕ→Tilt) (k q s:ℕ→ℝ) (dial:ℕ→ℕ→ℕ→Bool→ℝ)
    (large:10^6≤P) (age:(N:ℝ)≤P) (price:P≤(N:ℝ)^6) (n:1000≤N)
    (floor:∀h<C,1/P^m≤w h) (cap:∀h<C,w h≤25)
    (r:ℕ) (R:∀j≤r,Hardware (u j) (k j) (s j) (q j))
    (sep:∀j<r,10^12*q j≤q (j+1)) (start:4≤s 0) (time:∀j<r,s (j+1)=s j+1)
    (room:(12*(m+4*r))^2≤N) (size:∀j≤r,s j≤P ∧ q j≤P)
    (box:∀j≤r,∀h<blocks C (fun a=>sweepLength (q a)) j,∀i b,dial j h i b∈Set.Icc 0 1):
    let J:=fun j=>sweepLength (q j)
    let D:=design w u k q (1/(10^6*(N:ℝ))) dial r
    Funded D (1/(10^6*(N:ℝ))) P (blocks C J r) (m+4*r) ∧ Reserves D (blocks C J r):=by
  dsimp only
  induction r with
  | zero=>
    have F:=all_depths (R 0 le_rfl) n age price large start (size 0 le_rfl).2 (size 0 le_rfl).1
      (by simpa using room : (12*m)^2≤N) w floor (fun h hc=>by linarith only [cap h hc]) (dial 0) (box 0 le_rfl)
    have g:=strength_price (R 0 le_rfl) start (size 0 le_rfl).2 (size 0 le_rfl).1
    exact ⟨by simpa only [Nat.mul_zero,Nat.add_zero,design,blocks] using F,fund_seed F g.2 cap⟩
  | succ r ih=>
    have pr:(12*(m+4*r))^2≤N:=le_trans (Nat.pow_le_pow_left (by omega) 2) room
    obtain ⟨prev,keep⟩:=ih (fun j h=>R j (by omega)) (fun j h=>sep j (by omega))
      (fun j h=>time j (by omega)) pr (fun j h=>size j (by omega)) (fun j h=>box j (by omega))
    have s4(j:ℕ)(jc:j≤r+1):4≤s j:=by
      induction j with
      | zero=>exact start
      | succ j ih=>rw [time j jc];linarith only [ih (by omega)]
    have hr:=R (r+1) le_rfl
    rw [time r (by omega)] at hr
    have len:=design_len w u k q (1/(10^6*(N:ℝ))) dial r
    let J':=fun i=>sweepLength (q i)
    have addr:blocks C J' (r+1)=blocks C J' r*(2*(design w u k q (1/(10^6*(N:ℝ))) dial r).length):=by rw [len];rfl
    have fit:=size (r+1) le_rfl
    rw [time r (by omega)] at fit
    have a:(m+4*r)+4=m+4*(r+1):=by omega
    have b:=Envelope.extend prev keep (R r (by omega)) hr (sep r (by omega)) (design_gain ..) n age price large
      (by linarith only [s4 r (by omega)]) fit.2 fit.1 (a ▸ room) (dial (r+1)) (by rw [←addr];exact box _ le_rfl)
    rw [←a,addr]
    exact b

lemma continuous_design {X:Type*} [TopologicalSpace X] {w:X→ℕ→ℝ} {u:X→ℕ→Tilt} {k:X→ℕ→ℝ}
    {q:ℕ→ℝ} (α:ℝ) {dial:X→ℕ→ℕ→ℕ→Bool→ℝ} (src:∀i,Continuous (fun x=>w x i))
    (knobs:∀r h j b,Continuous (fun x=>dial x r h j b))
    (R:∀r,Nine.ContinuousTilt (fun x=>u x r) (fun x=>k x r)) (r:ℕ):
    ContinuousSchedule (fun x=>design (w x) (u x) (k x) q α (dial x) r) (sweepLength (q r)):=by
  induction r with
  | zero=>exact weighted_cont α _ src (R 0).plus (R 0).minus (R 0).fee (knobs 0)
  | succ r ih=>
    have pay(i:ℕ):Continuous (fun x=>flat (design (w x) (u x) (k x) q α (dial x) r) i):=by
      simp only [flat,design_len]
      exact ih.fine _ _
    exact weighted_cont α _ pay (R _).plus (R _).minus (R _).fee (knobs _)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

structure Program (n:ℕ) where
  C:ℕ
  f:ℕ→ℕ
  D:ℕ→Schedule
  J:ℕ→ℕ
  w:ℕ→Fin n→ℝ
  u:ℕ→Tilt
  k:ℕ→ℝ
  q:ℕ→ℝ
  s:ℕ→ℝ

variable {n:ℕ} (A:Program n)
structure Feasible (N P:ℝ) (m r:ℕ):Prop where
  positive:0<N
  price:0<P
  groups:0<A.C
  order:StrictMono A.f
  source:∀t i,0≤A.w t i
  ledger:0<r→∀h<A.C,(A.D 0).weight (A.C-1-h)=cumulative A.w (A.f (h+1))-cumulative A.w (A.f h)
  len:∀j<r,(A.D j).length=A.J j
  gain:∀j<r,Envelope.gain (A.D j)=strength (A.u j) (A.k j)
  cells:∀j<r,Hardware (A.u j) (A.k j) (A.s j) (A.q j)
  clock:∀j<r,N≤A.s j
  rise:∀j,j+1<r→A.s (j+1)=A.s j+1
  margin:∀j,j+1<r→10^12*A.q j≤A.q (j+1)
  funds:∀j<r,Funded (A.D j) (1/(10^6*N)) P (blocks A.C A.J j) (m+4*j)
  load:∀j,j+1<r→∀h<blocks A.C A.J (j+1),(A.D (j+1)).weight h=flat (A.D j) h

variable {A} {N P:ℝ} {m r:ℕ}

lemma Feasible.length (F:Feasible A N P m r) {j:ℕ} (jr:j<r):0<A.J j:=by
  rw [←F.len j jr];exact (F.funds j jr).positive

lemma Feasible.nonneg (F:Feasible A N P m r) {j:ℕ} (jr:j≤r):
    ∀t i,0≤weights A.C A.f A.J A.D A.w j t i:=by
  induction j with
  | zero=>exact F.source
  | succ j ih=>
    let R:=F.funds j jr
    have cp(a:ℕ)(ac:a≤j):0<blocks A.C A.J a:=by
      induction a with
      | zero=>exact F.groups
      | succ a ih=>
        have len:=F.length (show a<r by omega)
        exact Nat.mul_pos (ih (by omega)) (by omega)
    exact Nine.extended_positive _ (cp j le_rfl) R.positive (ih (by omega)) (fun h hc i ic b=>
      (one_div_pos.mpr (pow_pos F.price _)).le.trans (R.active h hc i ic b).1)

lemma Feasible.address_live (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C) {j:ℕ} (jr:j≤r):
    address A.C A.f A.J t j<blocks A.C A.J j:=by
  have l:=live (J:=A.J) tc j (fun i hi=>F.length (hi.trans_le jr))
  have g:=group (after (C:=A.C) (J:=A.J) first j) l
  dsimp only [address];dsimp only at g;omega

def atSignal (A:Program n) (t j:ℕ):=signal (A.D j) (address A.C A.f A.J t j)

lemma Feasible.charges (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C) {j:ℕ} (jr:j<r):
    let e:=shift A.C A.f A.J A.D A.w A.u A.k t j
    e≤0 ∧ |e|≤4*(1/N)*atSignal A t j:=by
  intro e
  let R:=F.funds j jr
  have H:=F.cells j jr
  have b:=billing F.order (F.ledger (by omega)) j (fun i h=>F.len i (by omega)) (fun i h=>F.length (j:=i) (by omega))
    (fun i h=>F.load i (by omega))
  have x:=R.localCorrection (ordered F.order A.J j) H.rates.2.2.1.le H.rates.2.2.2.1.le H.rates.1
    (H.rates.2.1.trans (by norm_num)) b (fun t _ i=>F.nonneg jr.le t i)
    (after (C:=A.C) (J:=A.J) first j) (live (J:=A.J) tc j (fun i h=>F.length (by omega)))
  change -(4*(A.u j).mean*atSignal A t j)≤e ∧ e≤0 at x
  have bound: (A.u j).mean≤1/N:=H.rates.2.2.2.2.1.trans (one_div_le_one_div_of_le F.positive (F.clock j jr))
  have sn:0≤atSignal A t j:=mul_nonneg R.windows.gn (R.windows.pf _ (F.address_live first tc jr.le))
  refine ⟨x.2,?_⟩;rw [abs_of_nonpos x.2];nlinarith only [x.1,mul_le_mul_of_nonneg_right bound sn]

lemma Feasible.signal_step (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C) {j:ℕ}
    (jr:j+1<r):10^8*atSignal A t (j+1)≤atSignal A t j:=by
  have lt:j<r:=by omega
  have len:=F.len j lt
  have B:=F.funds (j+1) jr
  have H:=F.cells (j+1) jr
  rw [F.rise j jr] at H
  let R:=F.funds j lt
  have W:Variable (A.D (j+1)) (1/(10^6*N)) (blocks A.C A.J j*(2*(A.D j).length)):=by
    rw [len];exact B.windows
  have pay(h:ℕ)(hc:h<blocks A.C A.J j)(i:ℕ)(ic:i<2*(A.D j).length):
      (A.D (j+1)).weight (h*(2*(A.D j).length)+i)=fineMass (A.D j) h i:=by
    have line: h*(2*(A.D j).length)+i<blocks A.C A.J (j+1):=by
      change _<blocks A.C A.J j*(2*A.J j)
      have cap:=Nat.mul_le_mul_right (2*(A.D j).length) hc
      rw [Nat.succ_mul] at cap
      rw [←len];omega
    rw [F.load j jr _ line,flatAt (A.D j) h ic]
  have shrink':=shrink R.windows W R.positive R.bound pay (F.cells j lt) H (F.margin j jr)
    (F.gain j lt) (F.gain (j+1) jr) (F.address_live first tc lt.le)
    (show 0<2*(A.D j).length by have:=R.positive;omega)
  dsimp only [atSignal]
  rw [digit_zero F.order first tc j (fun i h=>F.length (by omega))]
  rw [Nat.add_zero,len] at shrink'
  exact shrink'

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

variable {n r m:ℕ} {A:Program n} {N P:ℝ}

def multiplier (A:Program n) (r:ℕ):=∏j∈Finset.range r,(A.u j).unit (A.k j)
def drift (A:Program n) (t r:ℕ):=compose (fun j=>(A.u j).unit (A.k j)) (shift A.C A.f A.J A.D A.w A.u A.k t) 0 r

lemma Feasible.retention (F:Feasible A N P m r):3/4≤multiplier A r ∧ multiplier A r≤1:=by
  have bound(j:ℕ)(jr:j<r):1000*(2:ℝ)^j≤A.q j:=by
    induction j with
    | zero=>simpa only [pow_zero,mul_one] using (F.cells 0 jr).price
    | succ j ih=>
      have s:1000*(2:ℝ)^j≤A.q j:=ih (by omega)
      rw [pow_succ];nlinarith only [s,F.margin j jr,(F.cells j (by omega)).price]
  have ih(j:ℕ)(jr:j≤r):
      1-1/500+1/(500*(2:ℝ)^j)≤multiplier A j ∧ multiplier A j≤1:=by
    induction j with
    | zero=>norm_num [multiplier]
    | succ j ih=>
      obtain ⟨lo,hi⟩:=ih (by omega)
      obtain ⟨pos,cap⟩:=unit_charge (F.cells j jr)
      have rate:(A.u j).unit (A.k j)≤1:=(F.cells j jr).rates.2.2.2.2.2.2.2.2.2.2
      have un:0≤(A.u j).unit (A.k j):=by linarith only [(F.cells j jr).rates.2.2.2.2.2.2.2.2.2.1]
      have fee:1/A.q j≤1/(1000*(2:ℝ)^j):=one_div_le_one_div_of_le (by positivity) (bound j jr)
      rw [show multiplier A (j+1)=multiplier A j*((A.u j).unit (A.k j)) from Finset.prod_range_succ ..,pow_succ]
      constructor
      · have bill:=mul_le_mul_of_nonneg_right hi pos
        nlinarith only [lo,bill,cap,fee,show 1/(500*(2:ℝ)^j)=2*(1/(1000*2^j)) by ring,
          show 1/(500*((2:ℝ)^j*2))=1/(1000*2^j) by ring]
      · exact (mul_le_mul_of_nonneg_right hi un).trans (by simpa using rate)
  obtain ⟨lo,hi⟩:=ih r le_rfl
  exact ⟨by linarith only [lo,show 0≤1/(500*(2:ℝ)^r) by positivity],hi⟩

lemma Feasible.shift_bound (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C)
    {s:ℝ} (sn:0≤s) (entry:0<r→10^8*atSignal A t 0≤s):
    drift A t r≤0 ∧ 2*|drift A t r|≤1/(10^6*N)*s:=by
  let p:ℕ→ℝ:=fun j=>match j with | 0=>s | j+1=>atSignal A t j
  have a(j:ℕ)(jr:j<r):(A.u j).unit (A.k j)∈Set.Icc (0:ℝ) 1:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,lo,hi⟩:=(F.cells j jr).rates
    exact ⟨by linarith only [lo],hi⟩
  have mass(j:ℕ)(jr:j≤r):0≤p j:=by
    cases j with
    | zero=>exact sn
    | succ j=>
      have f:=(F.funds j jr).windows
      exact mul_nonneg f.gn (f.pf _ (F.address_live first tc (by omega)))
  have less(j:ℕ)(jr:j<r):10^8*p (j+1)≤p j:=by
    cases j with
    | zero=>exact entry jr
    | succ j=>exact F.signal_step first tc jr
  exact compose_budget F.positive a (fun j h=>(F.charges first tc h).1) mass less
    (fun j h=>(F.charges first tc h).2)

lemma Feasible.native_target (F:Feasible A N P m r) {t:ℕ} (first:A.f 0≤t) (tc:t<A.f A.C)
    {s B H w e:ℝ} (sn:0≤s) (entry:0<r→10^8*atSignal A t 0≤s)
    (hot:ThermalResolution.heat H≤B) (hp:4≤H) (dose:1/H≤w ∧ w≤1/4)
    (ghost:|e|≤1/(10*B)) (floor:4/H≤1/(10^6*N)*s):
    let θ:=1/(10^6*N)*s
    let x:=(SeparableLogisticBoxInverse.odds w/B-e-drift A t r)/(multiplier A r*θ)
    x∈Set.Icc 0 1 ∧ compose (fun j=>(A.u j).unit (A.k j)) (shift A.C A.f A.J A.D A.w A.u A.k t)
      (θ*x) r+e=SeparableLogisticBoxInverse.odds w/B:=by
  intro θ x
  have d:=F.shift_bound first tc sn entry
  have z:=normalized_inverse hot hp dose ghost floor F.retention.1 d.2 d.1
  refine ⟨z.1,?_⟩
  rw [compose_affine]
  exact z.2

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
