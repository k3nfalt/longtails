import LongTails.Proofs.SeparableLogisticTower.Resolution

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def finalDate (C:ℕ) (f J:ℕ→ℕ) (r l h j:ℕ) (b:Bool):=
  inherited (blocks C J (l+1)) (clock f J (l+1)) (fun i=>J (l+1+i)) (birthDate C f J l h j b) (r-l-1)

def finalRow (n r l:ℕ) (lr:l<r) (b:Bool):Fin (countRows n r):=
  ⟨2*(r-l-1)+(if b then 0 else 1),by rw [rows_formula];split <;> omega⟩

lemma final_live {C r l h j:ℕ} {f J:ℕ→ℕ} (M:StrictMono f) (lr:l<r)
    (hc:h<blocks C J l) (jc:j<J l) (b:Bool) (pos:∀i<r,0<J i):
    finalDate C f J r l h j b<clock f J r (blocks C J r):=by
  let d:=r-l-1
  have sum:l+1+d=r:=by dsimp only [d];omega
  have birth':=birth (ordered M J l) hc jc b
  have bound:birthDate C f J l h j b<clock f J (l+1) (blocks C J (l+1)):=birth'.2.1
  have paid:∀i<d,0<J (l+1+i):=fun i hi=>pos _ (by omega)
  have out:=live bound d paid
  rw [clock_add,blocks_add,sum] at out
  exact out

lemma Physical.time {I:Type} {L:Layout I} (Z:Physical L) (base:(L.f L.C:ℝ)≤L.P^6):
    (clock L.f L.J L.r (blocks L.C L.J L.r):ℝ)≤L.P^(6+2*L.r):=by
  have jp(j:ℕ)(jr:j<L.r):0<L.J j:=by
    have p:0<L.q j:=by linarith only [(Z.sched j jr).1]
    exact Nat.ceil_pos.mpr (by positivity)
  apply clock_scale Z.order (by linarith only [Z.price]) base jp
  intro j jr
  have p:0<L.q j:=by linarith only [(Z.sched j jr).1]
  have b:(L.J j:ℝ)<9*L.q j/5+1:=Nat.ceil_lt_add_one (by positivity)
  linarith only [b,(Z.sched j jr).2.1,Z.price]

def actualError {n:ℕ} (A:Program n) (G:Fin n→Fin n→ℝ) (bits:ℕ→Fin n→Option Bool) (B H:ℝ) (r t:ℕ) (i:Fin (countRows n r)):=
  ghost B (1/H) (tags A.C A.f A.J bits r) (grams G A.u A.k r)
    (orbit (grams G A.u A.k r) (weights A.C A.f A.J A.D A.w r)) t i

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section
variable {I:Type} {L:Layout I} {n:ℕ}

structure Family (L:Layout I) (n:ℕ) where
  B:ℝ
  H:ℝ
  price:ℝ
  bits:ℕ→Fin n→Option Bool
  G:L.X→Fin n→Fin n→ℝ
  w:L.X→ℕ→Fin n→ℝ
  mass:L.X→ℕ→ℝ

variable (V:Family L n)

def Family.A (x:L.X):=L.model x (V.w x) (V.mass x)
def Family.error (x:L.X) (t:ℕ) (i:Fin (countRows n L.r)):=actualError (V.A x) (V.G x) V.bits V.B V.H L.r t i
def Family.previous (j:ℕ):=if j=0 then V.price else L.q (j-1)
def Family.receipt (x:L.X) (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):=
  goal (V.A x) L.N V.B L.r l h j b (V.error x (finalDate L.C L.f L.J L.r l h j b) (finalRow n L.r l l.isLt b))

structure Certified (V:Family L n):Prop where
  layout:Physical L
  small:(n:ℝ)≤L.P
  span:(L.f L.C:ℝ)≤L.P^6
  heat:100000*L.P^(4+2*L.r)≤V.H
  mass2:0<L.r→∀x,∀h<L.C,1/L.P^2≤V.mass x h
  hot:ThermalResolution.heat V.H≤V.B
  price:0≤V.price
  head:0<L.r→1024*V.price≤L.q 0
  unit:∀x i j,|V.G x i j|≤1
  gc:∀i j,Continuous (fun x=>V.G x i j)
  wc:∀t i,Continuous (fun x=>V.w x t i)
  mc:∀h,Continuous (fun x=>V.mass x h)
  nonneg:∀x t i,0≤V.w x t i
  bill:∀x,∀h<L.C,V.mass x (L.C-1-h)=cumulative (V.w x) (L.f (h+1))-cumulative (V.w x) (L.f h)
  range:∀x,∀h<L.C,V.mass x h∈Set.Icc (1/L.P^L.m) 25

variable {V}
lemma Certified.feasible (Z:Certified V) (x:L.X):Feasible (V.A x) L.N L.P L.m L.r:=
  Z.layout.construct x (V.w x) (V.mass x) (Z.nonneg x) (Z.bill x) (fun h hc=>(Z.range x h hc).1) (fun h hc=>(Z.range x h hc).2)

lemma Certified.sharp_receipt (Z:Certified V) (x:L.X) (m:ℕ)
    (seed:∀h<L.C,1/L.P^m≤V.mass x h) (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    let D:=(V.A x).D l
    let R:=16384*L.P^(m+2*L.r)
    1/R≤D.amount h j b ∧ 8192/(10^6*(L.N:ℝ)*R)≤width D (1/(10^6*(L.N:ℝ))) h:=by
  intro D R
  let F:=Z.feasible x
  have p:=F.price
  have income:=F.cost_income (pow_pos p m) (fun _ k kc=>seed k kc) l.isLt
  have nc:0<(L.N:ℝ):=F.positive
  have got:=F.cost_step (pow_pos p m) l.isLt income h.isLt (show (j:ℕ)<((V.A x).D l).length by rw [F.len l l.isLt];exact j.isLt) b
  have pos:=F.cost_pos (pow_pos p m) ((l:ℕ)+1) l.isLt
  have cap:=Z.layout.last_charge l.isLt m
  exact ⟨(one_div_le_one_div_of_le pos cap).trans got.1,
    (div_le_div_of_nonneg_left (by norm_num) (mul_pos (show 0<10^6*(L.N:ℝ) by positivity) pos)
      (mul_le_mul_of_nonneg_left cap (by positivity))).trans got.2⟩

lemma Certified.resolved (Z:Certified V):
    let R:=16384*L.P^(2+2*L.r)
    4≤V.H ∧ 3/V.H≤1/(2*L.P^2)*(1/R) ∧ 1/V.H≤1/R ∧ 4/V.H≤8192/(10^6*(L.N:ℝ)*R):=
  thermal_floors Z.layout.price (by exact_mod_cast (show 0<L.N by have:=Z.layout.Nbig;omega)) Z.layout.affordable Z.heat

lemma Certified.local_bounds (Z:Certified V) (x:L.X) (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    let D:=(V.A x).D l
    1/V.H≤D.amount h j b ∧ 4/V.H≤width D (1/(10^6*(L.N:ℝ))) h:=by
  have t:=Z.sharp_receipt x 2 (Z.mass2 (by have:=l.isLt;omega) x) l h j b
  exact ⟨Z.resolved.2.2.1.trans t.1,Z.resolved.2.2.2.trans t.2⟩

lemma Certified.regular (Z:Certified V):Regular V.A L.C L.f L.J:=Z.layout.regular Z.wc Z.mc

lemma Certified.budget (Z:Certified V) (x:L.X) {t:ℕ} (live:t≤clock L.f L.J L.r (L.Cj L.r)) (i:Fin (countRows n L.r)):
    |V.error x t i|≤1/(10*V.B):=by
  have f:=Z.feasible x
  apply f.ghost (V.G x) (Z.unit x) V.bits (by have:=Z.resolved.1; linarith only [this]) Z.hot
  exact thermal_count (by linarith only [Z.layout.price]) Z.heat Z.small ((Nat.cast_le.mpr live).trans (Z.layout.time Z.span))

lemma Certified.error_cont (Z:Certified V) (t:ℕ) (i:Fin (countRows n L.r)):Continuous (fun x=>V.error x t i):=
  Z.regular.error V.B (1/V.H) V.bits Z.gc L.r t i

lemma Certified.receipt (Z:Certified V) (x:L.X) (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    V.receipt x l h j b∈Set.Icc 0 1:=by
  have F:=Z.feasible x
  have live:=final_live Z.layout.order l.isLt h.isLt j.isLt b (fun i hi=>F.length hi)
  have localB:=Z.local_bounds x l h j b
  exact F.local_goal l.isLt Z.resolved.1 Z.hot (Z.budget x live.le _) h.isLt j.isLt b localB.1 localB.2

lemma Certified.receipt_cont (Z:Certified V) (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    Continuous (fun x=>V.receipt x l h j b):=Z.regular.goal Z.feasible l.isLt h.isLt j.isLt b V.B (Z.error_cont _ _)

lemma Certified.fees (Z:Certified V) {j:ℕ} (jr:j<L.r):0≤V.previous j ∧ 1024*V.previous j≤L.q j:=by
  cases j with
  | zero=>exact ⟨Z.price,Z.head jr⟩
  | succ j=>
    have p:= (Z.layout.sched j (by omega)).1
    have g:=Z.layout.sep j jr
    simp only [Family.previous,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
    constructor <;> linarith only [p,g]

lemma Family.parts (V:Family L n) (x:L.X) (j:ℕ):
    ((V.A x).D j).plus=(V.A x).k j*((V.A x).u j).plus ∧
    ((V.A x).D j).minus=(V.A x).k j*((V.A x).u j).minus:=by cases j <;> exact ⟨rfl,rfl⟩

lemma Certified.shape (Z:Certified V) (x:L.X) (l:Fin L.r) (i:Fin 3):
    let a:=V.A x
    let g:=Nine.shape (a.D l) (L.Cj l) (a.u l) (a.k l) (V.previous l) (L.q l) i
    Nine.lower (C:=L.Cj l) (J:=L.J l) (L.q l) (.inl i)≤g ∧ g≤Nine.upper (C:=L.Cj l) (J:=L.J l) (L.q l) (.inl i):=by
  intro a g
  have H:=(Z.feasible x).cells l l.isLt
  have R:=(Z.feasible x).funds l l.isLt
  obtain ⟨a₁,a₂⟩:=V.parts x l
  obtain ⟨kp,_,up,um,_⟩:=H.rates
  have pu:0<(a.D l).plus:=a₁ ▸ mul_pos kp up
  have mu:0<(a.D l).minus:=a₂ ▸ mul_pos kp um
  have one:1/(a.s l)≤1:=(div_le_one (by linarith only [H.start])).mpr (by linarith only [H.start])
  obtain ⟨op,sep⟩:=Z.fees l.isLt
  fin_cases i
  · exact ⟨div_nonneg R.origin.1.1 pu.le,(div_le_one pu).mpr R.origin.1.2⟩
  · exact ⟨div_nonneg R.origin.2.1 mu.le,(div_le_one mu).mpr R.origin.2.2⟩
  · exact narrowPriceBox (by linarith only [(Z.layout.sched l l.isLt).1]) sep op H.fee ⟨up.le,H.plus.2.trans one⟩ ⟨um.le,H.minus.2.trans one⟩

lemma Certified.shape_cont (Z:Certified V) (l:Fin L.r) (i:Fin 3):
    Continuous (fun x=>let a:=V.A x;Nine.shape (a.D l) (L.Cj l) (a.u l) (a.k l) (V.previous l) (L.q l) i):=
  Nine.shapeC (Z.regular.sched l) (Z.regular.control l) (fun x=>(Z.feasible x).cells l l.isLt)
    (by linarith only [(Z.layout.sched l l.isLt).1]) (Z.fees l.isLt).1 (Z.fees l.isLt).2
    (fun x=>(V.parts x l).1) (fun x=>(V.parts x l).2) _ i

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

variable {I:Type} {L:Layout I} {n:ℕ}

def joint (V:Family L n) (root:L.X→I→ℝ) (x:L.X):L.Axis→ℝ:=
  Sum.elim (root x) (fun z=>Sum.elim
    (Nine.shape ((V.A x).D z.1) (L.Cj z.1) ((V.A x).u z.1) ((V.A x).k z.1) (V.previous z.1) (L.q z.1))
    (fun a=>V.receipt x z.1 a.1 a.2.1 a.2.2) z.2)

lemma Certified.fixed [Fintype I] {V:Family L n} (Z:Certified V) (root:L.X→I→ℝ) (ord:L.low≤L.high)
    (box:∀x,root x∈Set.Icc L.low L.high) (cont:∀i,Continuous (fun x=>root x i)):
    ∃x:L.X,joint V root x=x.val:=by
  have order:L.lo≤L.hi:=by
    rintro (i|⟨l,i⟩)
    · exact ord i
    · exact Nine.local_order (by linarith only [(Z.layout.sched l l.isLt).1]:0<L.q l) i
  have values(x:L.X)(i:L.Axis):L.lo i≤joint V root x i ∧ joint V root x i≤L.hi i:=by
    rcases i with i|⟨l,i|⟨h,j,b⟩⟩
    · exact ⟨(box x).1 i,(box x).2 i⟩
    · exact Z.shape x l i
    · exact Z.receipt x l h j b
  have regular(i:L.Axis):Continuous (fun x:L.X=>joint V root x i):=by
    rcases i with i|⟨l,i|⟨h,j,b⟩⟩
    · exact cont i
    · exact Z.shape_cont l i
    · exact Z.receipt_cont l h j b
  let F:ContinuousMap L.X L.X:=⟨fun x=>⟨joint V root x,fun i=>(values x i).1,fun i=>(values x i).2⟩,
    (continuous_pi regular).subtype_mk _⟩
  obtain ⟨x,fx⟩:=brouwer_fixed_point L.X (convex_Icc ..) isCompact_Icc ⟨L.lo,le_rfl,order⟩ F
  exact ⟨x,congrArg Subtype.val fx⟩

lemma shapes_fixed {V:Family L n} {root:L.X→I→ℝ} {x:L.X} (fix:joint V root x=x.val) (l:Fin L.r) (i:Fin 3):
    Nine.shape ((V.A x).D l) (L.Cj l) ((V.A x).u l) ((V.A x).k l) (V.previous l) (L.q l) i=
      (L.coords x l).val (.inl i):=congrFun fix (.inr ⟨l,.inl i⟩)

lemma dose_fixed {V:Family L n} {root:L.X→I→ℝ} {x:L.X} (fix:joint V root x=x.val) (l:Fin L.r)
    (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    Nine.activeTarget ((V.A x).D l) h j b=width ((V.A x).D l) L.α h*V.receipt x l h j b:=by
  have eq:V.receipt x l h j b=(L.coords x l).val (.inr (h,j,b)):=congrFun fix (.inr ⟨l,.inr (h,j,b)⟩)
  have knob:L.dial x l h j b=V.receipt x l h j b:=by
    simp only [Layout.dial,dite_eq_left l.isLt,Nine.knob,StackClock.coords,dite_eq_left (show (h:ℕ)<L.Cj l ∧ (j:ℕ)<L.J l from ⟨h.isLt,j.isLt⟩)]
    exact eq.symm
  have generic(t a z:ℕ)(v:Bool):
      Nine.activeTarget ((V.A x).D t) a z v=width ((V.A x).D t) L.α a*L.dial x t a z v:=by
    cases t <;> cases v <;> rfl
  exact (generic l h j b).trans (congrArg (fun z=>width ((V.A x).D l) L.α h*z) knob)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section
variable {n r:ℕ} {I:Type} {L:Layout I} {V:Family L n} {x:L.X} {root:L.X→I→ℝ}

lemma Family.launch (V:Family L n) (x:L.X) (fp:0<L.f 0) (base:cumulative (V.w x) (L.f 0)=L.s) (j:ℕ):
    cumulative (weights L.C L.f L.J (V.A x).D (V.w x) j) (clock L.f L.J j 0)=L.sj j:=by
  have all(v:ℕ):cumulative (weights L.C L.f L.J (V.A x).D (V.w x) v) (L.f 0)=L.sj v:=by
    induction v with
    | zero=>simpa only [Layout.sj,Nat.cast_zero,add_zero,weights,countRows] using base
    | succ v ih=>
      have pos:0<clock L.f L.J v 0:=by rw [origin];exact fp
      have a:=StackClock.launch (C:=L.Cj v) ((V.A x).D v) (weights L.C L.f L.J (V.A x).D (V.w x) v) pos le_rfl
      rw [origin,ih] at a
      change cumulative _ _=L.sj v+1 at a
      change cumulative (weights L.C L.f L.J (V.A x).D (V.w x) (v+1)) (L.f 0)=L.sj v+1 at a
      rw [a];simp [Layout.sj];ring
  rw [origin];exact all j

lemma fee_calibrated (Z:Certified V) (fix:joint V root x=x.val) (l:Fin L.r):
    ((V.A x).u l).cost ((V.A x).k l) (V.previous l)=L.q l:=by
  have val:=shapes_fixed fix l 2
  have paid:((V.A x).k l)=Nine.fee (L.coords x l):=by simp [Family.A,Layout.model,Layout.fee,l.isLt]
  apply costAtFix (Z.layout.hardware x l.isLt).rates.1
  exact paid.trans val.symm

lemma stages (Z:Certified V) (fix:joint V root x=x.val) (fp:0<L.f 0) (base:cumulative (V.w x) (L.f 0)=L.s)
    (l:ℕ) (lr:l<L.r):
    let a:=V.A x
    Layer (clock L.f L.J l) (L.Cj l) (a.D l) (weights L.C L.f L.J a.D (V.w x) l) (a.u l) (a.k l):=by
  intro a
  let j:Fin L.r:=⟨l,lr⟩
  have F:=Z.feasible x
  have H:=F.cells l lr
  have R:=F.funds l lr
  have parts:=V.parts x l
  have T:a.u l=Nine.tiltAt (L.sj l) (L.coords x j):=by simp [a,Family.A,Layout.model,Layout.tilt,lr,j]
  have K:a.k l=Nine.fee (L.coords x j):=by simp [a,Family.A,Layout.model,Layout.fee,lr,j]
  have hardware:Hardware (Nine.tiltAt (L.sj l) (L.coords x j)) (Nine.fee (L.coords x j)) (L.sj l) (L.q l):=by
    rw [←T,←K];exact H
  have init:=Nine.landed (L.coords x j) (a.D l) hardware (shapes_fixed fix j 0) (shapes_fixed fix j 1)
    (by rw [←K,←T];exact parts.1) (by rw [←K,←T];exact parts.2)
  have rate(t:ℕ):(a.D t).rate=1-2*a.k t:=by cases t <;> rfl
  refine ⟨ordered Z.layout.order _ _,by rw [origin];exact fp,R.positive,H.rates.2.1.trans_lt (by norm_num),rate l,parts.1,parts.2,?_,?_⟩
  · exact billing F.order (F.ledger (by omega)) l (fun j h=>F.len j (by omega)) (fun j h=>F.length (by omega))
      (fun j h=>F.load j (by omega))
  · rw [V.launch x fp base l,K];exact init

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
