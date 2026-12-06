import LongTails.Proofs.SeparableLogisticTower.Exposure

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section
structure Funded (D:Schedule) (α P:ℝ) (C m:ℕ) : Prop where
  windows : Variable D α C
  positive : 0<D.length
  bound : ∀h<C,Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h)
  active : ∀h<C,∀i<D.length,∀side,D.amount h i side∈Set.Icc (1/P^(m+4)) (1/4)
  width : ∀h<C,4/P^(m+6)≤Envelope.width D α h
  origin : (D.stop C).p∈Set.Icc 0 D.plus ∧ (D.stop C).m∈Set.Icc 0 D.minus
  income : ∀h<C,D.weight h≤32

lemma width_lower {D:Schedule} {α:ℝ} {C:ℕ} (A:Variable D α C) {P:ℝ} (large:10^6≤P)
    (g:1/P^3≤gain D) (knob:1/P^2≤α) {h:ℕ} (hc:h<C) (m:ℕ) (base:1/P^m≤D.weight h):
    4/P^(m+6)≤Envelope.width D α h:=by
  have pp:0<P:=by linarith only [large]
  have prof:1/P^m≤profile D h:=base.trans (le_add_of_nonneg_left (A.hist h hc.le))
  have bill:=mul_le_mul knob (mul_le_mul g prof (by positivity) A.gn) (by positivity) A.tiny.1
  change 1/P^2*(1/P^3*(1/P^m))≤Envelope.width D α h at bill
  apply le_trans _ bill
  rw [pow_add]
  field_simp
  linarith only [large]

lemma all_depths {N:ℕ} {u:Tilt} {k S c P:ℝ} (H:Hardware u k S c) (n:1000≤N)
    (age:(N:ℝ)≤P) (price:P≤(N:ℝ)^6) (large:10^6≤P) (start:4≤S) (top:c≤P) (supply:S≤P)
    {C m:ℕ} (depth:(12*m)^2≤N) (w:ℕ→ℝ) (low:∀h<C,1/P^m≤w h) (high:∀h<C,w h≤32)
    (knob:ℕ→ℕ→Bool→ℝ) (unit:∀h<C,∀j b,knob h j b∈Set.Icc 0 1) :
    let α:=1/(10^6*(N:ℝ))
    let D:=weighted w u k α (sweepLength c) knob
    Funded D α P C m := by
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
  obtain ⟨αpos,αup,decay,_⟩:=window_scales n ρp d.2 d.1 pp price
  have mn:u.minus≤2*u.plus:=by linarith only [H.minus.2,H.plus.1,show 2*(1/(2*S))=1/S by ring]
  have A:Variable D α C:=weighted_variable kp.le ku up.le um.le mn ⟨αpos.le,αup⟩ d
    (fun h hc=>(one_div_pos.mpr (pow_pos pp m)).le.trans (low h hc)) unit
  have len:0<D.length:=Nat.ceil_pos.mpr (by positivity)
  have discard:=memory_depth (show 1≤N by omega) depth pp price ρp d.2
  have top' (h:ℕ) (hc:h<C):Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h):=
    A.end_upper (by norm_num : (0:ℝ)≤32) low high N discard decay hc
  have g:=strength_price H start top supply
  have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have normal:=normalized_knob large np age
  exact ⟨A,len,top',fun h hc j jc b=>transfer A large g m low high top' hc jc b,
    fun h hc=>width_lower A large g.1 normal hc m (low h hc),
    landing_box A len high top' ⟨b1,b2⟩,high⟩

lemma Funded.next_low {D:Schedule} {α P:ℝ} {C m:ℕ} (R:Funded D α P C m) {i:ℕ} (ic:i<C*(2*D.length)) :
    1/P^(m+4)≤flat D i :=by
  have pos:0<2*D.length:=by have:=R.positive;omega
  have h:i/(2*D.length)<C:=(Nat.div_lt_iff_lt_mul pos).mpr ic
  have j:=Nat.mod_lt i pos
  have paid:=(R.active _ h _ (show (i%(2*D.length))/2<D.length by omega) (decide ((i%(2*D.length))%2=0))).1
  dsimp only [flat,fineMass]
  split <;> linarith only [paid,R.windows.pos _ h]


end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

def Reserves (D:Schedule) (C:ℕ):Prop:=∀h<C,D.weight h+7*signal D h≤32

lemma fund_seed {D:Schedule} {C m:ℕ} {α P:ℝ} (A:Funded D α P C m)
    (g:216*gain D≤1/4) (base:∀h<C,D.weight h≤25) : Reserves D C:=by
  intro h hc
  have s:profile D h≤29:=by
    dsimp only [profile]
    linarith only [short_history A.windows A.income h hc.le,base h hc]
  unfold signal
  nlinarith only [mul_le_mul_of_nonneg_left s A.windows.gn,base h hc,g]

lemma extend {D:Schedule} {C m N:ℕ} {P S c d k l:ℝ} {u v:Tilt}
    (A:Funded D (1/(10^6*(N:ℝ))) P C m) (cap:Reserves D C)
    (H:Hardware u k S c) (F:Hardware v l (S+1) d) (sep:10^12*c≤d)
    (eq:gain D=strength u k) (n:1000≤N) (age:(N:ℝ)≤P) (price:P≤(N:ℝ)^6)
    (large:10^6≤P) (offset:4≤S+1) (top:d≤P) (supply:S+1≤P) (room:(12*(m+4))^2≤N)
    (knob:ℕ→ℕ→Bool→ℝ) (unit:∀h<C*(2*D.length),∀j b,knob h j b∈Set.Icc 0 1):
    let G:=weighted (flat D) v l (1/(10^6*(N:ℝ))) (sweepLength d) knob
    Funded G (1/(10^6*(N:ℝ))) P (C*(2*D.length)) (m+4) ∧ Reserves G (C*(2*D.length)):=by
  intro G
  let K:=2*D.length
  have kp:0<K:=by dsimp only [K];have:=A.positive;omega
  have amount {h i:ℕ} (hc:h<C) (ic:i<K):fineMass D h i≤6*signal D h+D.weight h:=by
    have a:=A.windows.amount_upper hc (show i/2<D.length by dsimp only [K] at ic;omega) (A.bound h hc) (decide (i%2=0))
    change D.amount h (i/2) (decide (i%2=0))≤6*signal D h at a
    dsimp only [fineMass]
    split <;> linarith only [a,A.windows.pos h hc]
  have addr(j:ℕ):j/K*K+j%K=j:=Nat.div_add_mod' j K
  have high(h:ℕ)(hc:h<C*K):flat D h≤32:=by
    have g:h/K<C:=(Nat.div_lt_iff_lt_mul kp).mpr hc
    have bound:=amount g (Nat.mod_lt h kp)
    change fineMass D (h/K) (h%K)≤32
    linarith only [cap _ g,bound,show 0≤signal D (h/K) from mul_nonneg A.windows.gn (A.windows.pf _ g)]
  have B:=all_depths F n age price large offset top supply room (flat D)
    (fun _ hc=>A.next_low hc) high knob unit
  refine ⟨B,?_⟩
  intro j jc
  have g:j/K<C:=(Nat.div_lt_iff_lt_mul kp).mpr jc
  have gt:=funding_contract A.windows B.windows A.positive A.bound (fun h _ i hi=>flatAt D h hi)
    H F sep eq (show gain G=strength v l from rfl) g (Nat.mod_lt j kp)
  dsimp only at gt
  change G.weight (j/K*K+j%K)+7*signal G (j/K*K+j%K)≤D.weight (j/K)+7*signal D (j/K) at gt
  rw [addr] at gt
  exact gt.trans (cap _ g)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

def compose (a e:ℕ→ℝ) (x:ℝ):ℕ→ℝ
| 0=>x
| t+1=>a t*compose a e x t+e t

lemma compose_affine (a e:ℕ→ℝ) (x:ℝ) (r:ℕ):
    compose a e x r=(∏i∈Finset.range r,a i)*x+compose a e 0 r:=by
  induction r with
  | zero=>simp [compose]
  | succ r ih=>simp only [compose,Finset.prod_range_succ,ih];ring

lemma compose_budget {N:ℝ} (np:0<N) {s a e:ℕ→ℝ} {r:ℕ}
    (interval:∀j<r,a j∈Set.Icc 0 1) (cold:∀j<r,e j≤0)
    (signals:∀j≤r,0≤s j) (contract:∀j<r,10^8*s (j+1)≤s j)
    (charge:∀j<r,|e j|≤4*(1/N)*s (j+1)):
    compose a e 0 r≤0 ∧ 2*|compose a e 0 r|≤1/(10^6*N)*s 0:=by
  have bill(j:ℕ)(jc:j<r):(10^6*N)*(2*|e j|)≤s j-s (j+1):=by
    have h:=mul_le_mul_of_nonneg_left (charge j jc) np.le
    rw [show N*(4*(1/N)*s (j+1))=4*s (j+1) by field_simp] at h
    nlinarith only [h,contract j jc,signals (j+1) jc]
  have ih(t:ℕ)(tc:t≤r):compose a e 0 t≤0 ∧ (10^6*N)*(2*|compose a e 0 t|)+s t≤s 0:=by
    induction t with
    | zero=>simp [compose]
    | succ t prev=>
      obtain ⟨neg,spent⟩:=prev (by omega)
      have I:=interval t tc
      have neg':compose a e 0 (t+1)≤0:=add_nonpos (mul_nonpos_of_nonneg_of_nonpos I.1 neg) (cold t tc)
      refine ⟨neg',?_⟩
      have save:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right I.2 neg) (by positivity:0≤2*(10^6*N))
      have extra:=bill t tc
      rw [abs_of_nonpos neg] at spent
      rw [abs_of_nonpos (cold t tc)] at extra
      rw [abs_of_nonpos neg',compose]
      nlinarith only [spent,save,extra]
  obtain ⟨neg,spent⟩:=ih r le_rfl
  refine ⟨neg,?_⟩
  rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
  nlinarith only [spent,signals r le_rfl]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section
lemma Funded.localCorrection {n C:ℕ} {f:ℕ→ℕ} {D:Schedule} {u:Tilt} {k:ℝ} {w:ℕ→Fin n→ℝ}
    {α P:ℝ} {m:ℕ} (R:Funded D α P C m) (mono:StrictMono f)
    (up:0≤u.plus) (um:0≤u.minus) (kp:0<k) (ku:k≤1/2)
    (weight:∀h<C,D.weight (C-1-h)=cumulative w (f (h+1))-cumulative w (f h))
    (nn:∀t<f C,∀i,0≤w t i) {j:ℕ} (late:f 0≤j) (live:j<f C) :
    let z:=oldState f C D k w j;
    -(4*u.mean*signal D (C-1-oldBlock f C j))≤u.correction k z.p z.m ∧ u.correction k z.p z.m≤0 := by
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
  exact ⟨by dsimp only [signal]; nlinarith only [(abs_le.mp U).1],cold⟩




end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope
