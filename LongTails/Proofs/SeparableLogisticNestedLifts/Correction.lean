import LongTails.Proofs.SeparableLogisticNestedLifts.Scales

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
noncomputable section

lemma monotone_sum {n:ℕ} (w:ℕ→Fin n→ℝ) {stop:ℕ} (nn:∀t<stop,∀i,0≤w t i) {a b:ℕ}
    (ab:a≤b) (bs:b≤stop) : cumulative w a≤cumulative w b := by
  induction b,ab using Nat.le_induction with
  | base=>exact le_rfl
  | succ b _ ih=>
    change _≤cumulative w b+∑i,w b i
    exact (ih (by omega)).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>nn b (by omega) i)))

lemma laterCorrection {n C:ℕ} {f:ℕ→ℕ} {D:Schedule} {u:Tilt} {k:ℝ} {w:ℕ→Fin n→ℝ}
    {α P:ℝ} {m:ℕ} (R:Ready D α P C m) (mono:StrictMono f)
    (up:0≤u.plus) (um:0≤u.minus) (kp:0<k) (ku:k≤1/2)
    (weight:∀h<C,D.weight (C-1-h)=cumulative w (f (h+1))-cumulative w (f h))
    (nn:∀t<f C,∀i,0≤w t i) {j:ℕ} (late:f 0≤j) (live:j<f C) :
    let z:=oldState f C D k w j;
    -(144*u.mean*gain D)≤u.correction k z.p z.m ∧ u.correction k z.p z.m≤0 := by
  let h:=oldBlock f C j
  let a:=C-1-h
  have g:=group late live
  change h<C ∧ f h≤j ∧ j<f (h+1) at g
  have ac:a<C:=by dsimp only [a];omega
  have bound:f (h+1)≤f C:=mono.monotone g.1
  let r:=cumulative w (f (h+1))-cumulative w j
  have rp:0≤r:=sub_nonneg.mpr (monotone_sum w nn g.2.2.le bound)
  have ru:r≤D.weight a:=by
    rw [weight h g.1]
    exact sub_le_sub_left (monotone_sum w nn g.2.1 live.le) _
  let s:=addBlock (D.stop a) D.plus D.minus r
  intro z
  have same:z=s:=by
    simp only [z,oldState,ite_eq_right (not_lt.mpr late),leftover]
    change addBlock (D.stop a) D.plus D.minus (_-cumulative w (f h+(j-f h)))=s
    rw [Nat.add_sub_of_le g.2.1]
  have U:=R.windows.unspent ac rp ru R.positive (R.bound a ac) up um kp ku
  change |u.correction k s.p s.m|≤u.mean*(4*(gain D*profile D a)) at U
  have F:profile D a≤36:=by
    change Envelope.history (carry D) D.weight a+D.weight a≤36
    linarith only [short_history R.windows R.income a ac.le,R.income a ac]
  have mpos:0≤u.mean:=(abs_nonneg _).trans (u.balance up um)
  have fee:=mul_le_mul_of_nonneg_left F (mul_nonneg mpos R.windows.gn)
  have stopNN (v:ℕ) (vc:v<C):0≤(D.stop v).p ∧ 0≤(D.stop v).m:=by
    cases v with
    | zero=>exact ⟨le_rfl,le_rfl⟩
    | succ a=>
      obtain ⟨i,eq⟩:=Nat.exists_eq_succ_of_ne_zero R.positive.ne'
      have idx:i<D.length:=by omega
      have earn:=R.windows.receipt (show a<C by omega) idx false
      have nn':0≤D.amount a i false:=(div_nonneg (mul_nonneg R.windows.gn (R.windows.pf a (by omega))) (by norm_num)).trans earn
      change 0≤(D.stage a D.length).p ∧ 0≤(D.stage a D.length).m
      rw [eq]
      exact ⟨add_nonneg (R.windows.left a (by omega) i).1 (mul_nonneg R.windows.qn nn'),(R.windows.right a (by omega) i).1⟩
  have nonnegStop:=stopNN a ac
  have sn:0≤s.p ∧ 0≤s.m:=⟨add_nonneg nonnegStop.1 (mul_nonneg R.windows.pn rp),
    add_nonneg nonnegStop.2 (mul_nonneg R.windows.mn rp)⟩
  have cold:=(u.cold up um kp ku sn.1 sn.2 (le_max_left s.p s.m) (le_max_right s.p s.m)).2
  rw [same]
  exact ⟨by nlinarith only [(abs_le.mp U).1,fee],cold⟩

lemma double_inverse {c₁ c₂ V U δ B H Q w:ℝ} (small:4≤H) (hot:ThermalResolution.heat H≤B)
    (d:1/H≤w ∧ w≤3/4) (ghost:|δ|≤1/(10*B)) (qp:0<Q) (scale:8*Q≤H)
    (coarse: -(1/(16*Q))≤c₁ ∧ c₁≤0) (fine: -(1/(16*Q))≤c₂ ∧ c₂≤0)
    (fit:3/4≤V ∧ V≤1) (inner:3/4≤U) :
    let a:=(SeparableLogisticBoxInverse.odds w/B-δ-(V*c₁+c₂))/(V*U)
    |a|≤1/Q ∧ (w≤1/4→0≤a) ∧ V*(U*a+c₁)+c₂+δ=SeparableLogisticBoxInverse.odds w/B := by
  intro a
  have vp:0≤V:=by linarith only [fit.1]
  have first:=mul_le_mul_of_nonneg_left coarse.1 vp
  have bill:-(1/(8*Q))≤V*c₁+c₂ ∧ V*c₁+c₂≤0:=by
    have cheap:=mul_le_mul_of_nonneg_right fit.2 (one_div_pos.mpr (show 0<16*Q by positivity)).le
    constructor
    · nlinarith only [first,fine.1,cheap,show 2*(1/(16*Q))=1/(8*Q) by ring]
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos vp coarse.2) fine.2
  have unit:1/2≤V*U:=by nlinarith only [mul_le_mul fit.1 inner (by norm_num : (0:ℝ)≤3/4) vp]
  have match':=tiltTarget small hot d.1 d.2 ghost qp scale bill unit
  change |a|≤1/Q ∧ _ ∧ V*U*a+(V*c₁+c₂)+δ=_ at match'
  exact ⟨match'.1,match'.2.1,by linarith only [match'.2.2,show V*(U*a+c₁)+c₂+δ=V*U*a+(V*c₁+c₂)+δ by ring]⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
noncomputable section

structure TwoReady (D G:Schedule) (α P:ℝ) (C:ℕ) : Prop where
  first : Ready D α P C 4
  second : Ready G α P (C*(2*D.length)) 8
  dates : ∀h<C,∀i<2*D.length,G.weight (h*(2*D.length)+i)=Envelope.fineMass D h i

lemma twoReady {N C:ℕ} {u v:Tilt} {k l S c P:ℝ} (H:Hardware u k S c) (F:Hardware v l (S+1) P)
    (n:1000≤N) (age:(N:ℝ)≤S) (old:4≤S) (cheap:10^12*c≤P) (supply:S+1≤P)
    (large:10^6≤P) (cost:P≤(N:ℝ)^6) (w:ℕ→ℝ) (floor:∀h<C,1/P^4≤w h) (maxw:∀h<C,w h≤25)
    (a b:ℕ→ℕ→Bool→ℝ) (abox:∀h<C,∀j side,a h j side∈Set.Icc 0 1)
    (bbox:∀h<C*(2*sweepLength c),∀j side,b h j side∈Set.Icc 0 1) :
    let α:=1/(10^6*(N:ℝ))
    let D:=weighted w u k α (sweepLength c) a
    let G:=weighted (flat D) v l α (sweepLength P) b
    TwoReady D G α P C := by
  intro α D G
  have age':(N:ℝ)≤P:=by linarith only [age,supply]
  have top:c≤P:=by nlinarith only [cheap,H.price]
  have upper:∀h<C,w h≤32:=fun h hc=>by linarith only [maxw h hc]
  have R:Ready D α P C 4:=prepared H n age' cost large old top (by linarith only [supply]) (by decide) w floor upper a abox
  have low (h:ℕ) (hc:h<C*(2*D.length)):1/P^8≤flat D h:=R.next_low hc
  have high (h:ℕ) (hc:h<C*(2*D.length)):flat D h≤32:=by linarith only [R.next_high (by norm_num : (0:ℝ)≤25) maxw hc]
  exact ⟨R,prepared F n age' cost large (by linarith only [old]) le_rfl supply (by decide) (flat D) low high b bbox,
    fun h _ i hi=>flatAt D h hi⟩

lemma TwoReady.inner_feedback {D G:Schedule} {α P:ℝ} {C:ℕ} (R:TwoReady D G α P C)
    {u:Tilt} {k B error:ℝ} (up:0≤u.plus) (um:0≤u.minus) (kp:0<k) (ku:k≤1/2)
    (unit:3/4≤u.unit k) (large:10^6≤P) (hot:ThermalResolution.heat (P^20)≤B)
    (finance:80*u.mean*gain G*(1+6*gain D)≤α*gain D)
    (ghost:|error|≤1/(10*B)) {h i:ℕ} (hc:h<C) (ic:i<2*D.length) :
    let s:=h*(2*D.length)+i
    let z:=G.endOfSweep s
    let weight:=D.amount h (i/2) (decide (i%2=0))
    let δ:=u.correction k z.p z.m
    let θ:=Envelope.width D α h
    let x:=(SeparableLogisticBoxInverse.odds weight/B-error-δ)/(u.unit k*θ)
    x∈Set.Icc 0 1 ∧ u.unit k*(θ*x)+δ+error=SeparableLogisticBoxInverse.odds weight/B := by
  intro s z weight δ θ x
  have sp:s<C*(2*D.length):=by
    have t:=Nat.mul_le_mul_right (2*D.length) (show h+1≤C by omega)
    rw [Nat.succ_mul h] at t
    dsimp only [s];omega
  have pay:=R.second.windows.pos s sp
  have shift:=R.first.windows.nested_width R.second.windows R.first.positive R.second.positive
    R.first.bound R.second.bound R.dates up um kp ku finance hc ic pay (le_refl (G.weight s))
  change 2*|δ|≤θ at shift
  have pc:0<P:=by linarith only [large]
  have p1:1≤P:=by linarith only [large]
  have hp:4≤P^20:=(show 4≤P by linarith only [large]).trans (by simpa only [pow_one] using pow_le_pow_right₀ p1 (show 1≤20 by decide))
  have d:=(R.first.active h hc (i/2) (by omega) (decide (i%2=0)))
  change weight∈Set.Icc (1/P^8) (1/4) at d
  have ratio:1/P^20≤weight:=(one_div_le_one_div_of_le (pow_pos pc 8) (pow_le_pow_right₀ p1 (show 8≤20 by decide))).trans d.1
  have sign:δ≤0:=by
    have left:=R.second.windows.start_lower sp R.second.positive
    have pp:0≤z.p:=(div_nonneg (mul_nonneg R.second.windows.gn (R.second.windows.pf s sp)) (by norm_num)).trans left.2
    have mstop (a:ℕ) (ac:a<C*(2*D.length)):0≤(G.stop a).m:=by
      cases a with
      | zero=>exact le_rfl
      | succ s=>
        obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero R.second.positive.ne'
        change 0≤(G.stage s G.length).m
        rw [eq]
        exact (R.second.windows.right s (by omega) j).1
    have p':0≤z.m:=add_nonneg (mstop s sp) (mul_nonneg R.second.windows.mn pay)
    exact (u.cold up um kp ku pp p' (le_max_left ..) (le_max_right ..)).2
  exact normalized_inverse hot hp ⟨ratio,d.2⟩ ghost (R.first.width h hc) unit shift sign

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock
