import LongTails.Proofs.SeparableLogisticTower.Contacts
import LongTails.Proofs.SeparableLogisticNestedLifts.Continuity
import LongTails.Proofs.SeparableLogisticNestedLifts.Parameters

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section
variable {X:Type*} [TopologicalSpace X] {n C:ℕ} {f J:ℕ→ℕ} {A:X→Program n}

structure Regular (A:X→Program n) (C:ℕ) (f J:ℕ→ℕ):Prop where
  count:∀x,(A x).C=C
  time:∀x,(A x).f=f
  length:∀x,(A x).J=J
  src:∀t i,Continuous (fun x=>(A x).w t i)
  sched:∀r,ContinuousSchedule (fun x=>(A x).D r) (J r)
  control:∀r,Nine.ContinuousTilt (fun x=>(A x).u r) (fun x=>(A x).k r)

lemma Regular.wcont (R:Regular A C f J) (r t:ℕ) (i:Fin (countRows n r)):
    Continuous (fun x=>weights (A x).C (A x).f (A x).J (A x).D (A x).w r t i):=by
  induction r generalizing t with
  | zero=>exact R.src t i
  | succ r ih=>
    simp only [weights,R.count,R.time,R.length]
    apply Nine.extended_cont (R.sched r)
    intro t i
    simpa only [R.count,R.time,R.length] using ih t i

lemma Regular.tail (R:Regular A C f J):Regular (fun x=>(A x).tail) (C*(2*J 0)) (StackClock.next f (2*J 0)) (drop J):=by
  refine ⟨fun x=>by simp [Program.tail,R.count,R.length],fun x=>by simp [Program.tail,R.time,R.length],
    fun x=>by simp [Program.tail,R.length],?_,fun r=>R.sched (r+1),fun r=>R.control (r+1)⟩
  intro t i
  simpa only [Program.tail,R.count,R.time] using Nine.extended_cont (R.sched 0) f C R.src t i

lemma Regular.suffix (R:Regular A C f J) (b:ℕ):
    Regular (fun x=>(A x).suffix b) (blocks C J b) (clock f J b) (fun i=>J (b+i)):=by
  refine ⟨fun x=>by simp [Program.suffix,R.count,R.length],fun x=>by simp [Program.suffix,R.time,R.length],
    fun x=>by simp [Program.suffix,R.length],R.wcont b,fun i=>R.sched (b+i),fun i=>R.control (b+i)⟩

lemma Regular.matrix {G:X→Fin n→Fin n→ℝ} (R:Regular A C f J)
    (base:∀i j,Continuous (fun x=>G x i j)) (r:ℕ) (i j:Fin (countRows n r)):
    Continuous (fun x=>grams (G x) (A x).u (A x).k r i j):=by
  induction r with
  | zero=>exact base i j
  | succ r ih=>exact (R.control r).matrix ih i j

lemma Regular.shift (R:Regular A C f J) (t j:ℕ):Continuous (fun x=>Tower.shift (A x).C (A x).f (A x).J (A x).D (A x).w (A x).u (A x).k t j):=by
  unfold Tower.shift
  simp only [R.time,R.count,R.length]
  apply (R.control j).correction
  apply Nine.state_cont (R.sched j) _ _ (R.control j).fee
  intro t i;simpa only [R.time,R.count,R.length] using R.wcont j t i

lemma Regular.drift (R:Regular A C f J) (t r:ℕ):Continuous (fun x=>Tower.drift (A x) t r):=by
  induction r with
  | zero=>exact continuous_const
  | succ r ih=>exact ((R.control r).unit.mul ih).add (R.shift t r)

lemma Regular.product (R:Regular A C f J) (r:ℕ):Continuous (fun x=>multiplier (A x) r):=by
  induction r with
  | zero=>simpa only [multiplier,Finset.range_zero,Finset.prod_empty] using (continuous_const : Continuous (fun _:X=>(1:ℝ)))
  | succ r ih=>
    have id (x:X):multiplier (A x) (r+1)=multiplier (A x) r*((A x).u r).unit ((A x).k r):=Finset.prod_range_succ ..
    simp only [id];exact ih.mul (R.control r).unit

lemma Regular.error {G:X→Fin n→Fin n→ℝ} (R:Regular A C f J) (B ω:ℝ) (bits:ℕ→Fin n→Option Bool)
    (base:∀i j,Continuous (fun x=>G x i j)) (r t:ℕ) (i:Fin (countRows n r)):
    Continuous (fun x=>ghost B ω (tags C f J bits r) (grams (G x) (A x).u (A x).k r)
      (orbit (grams (G x) (A x).u (A x).k r) (weights (A x).C (A x).f (A x).J (A x).D (A x).w r)) t i):=by
  exact ghost_continuous B ω (tags C f J bits r) _ _ (R.matrix base r) (Nine.orbit_cont (R.matrix base r) (R.wcont r)) t i

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

lemma clock_scale {C r:ℕ} {f J:ℕ→ℕ} {P:ℝ} (M:StrictMono f) (large:5≤P)
    (base:(f C:ℝ)≤P^6) (pos:∀j<r,0<J j) (size:∀j<r,2*(J j:ℝ)≤4*P):
    (clock f J r (blocks C J r):ℝ)≤P^(6+2*r):=by
  induction r with
  | zero=>simpa [clock,blocks] using base
  | succ r ih=>
    have old:=ih (fun j jc=>pos j (by omega)) (fun j jc=>size j (by omega))
    let c:=blocks C J r
    let g:=clock f J r
    have cnt:g 0+c≤g c:=by
      have bound(i:ℕ):g 0+i≤g i:=by
        induction i with
        | zero=>simp
        | succ i ih=>
          have s:=ordered M J r (Nat.lt_succ_self i)
          change g i<g (i+1) at s
          omega
      exact bound c
    have paid:(c:ℝ)≤g c:=by exact_mod_cast (show c≤g c by omega)
    have exp:6+2*(r+1)=6+2*r+2:=by omega
    change (StackClock.next g (2*J r) (c*(2*J r)):ℝ)≤_
    rw [boundary _ _ _ (by have:=pos r (by omega);omega),exp,pow_add]
    dsimp only [edge]
    push_cast
    have p0:0≤P:=by linarith only [large]
    have q:1+4*P≤P^2:=by nlinarith only [mul_le_mul_of_nonneg_right large p0,large]
    change (g c:ℝ)≤P^(6+2*r) at old
    have s:=mul_le_mul (paid.trans old) (size r (by omega)) (by positivity) (pow_nonneg p0 _)
    nlinarith only [old,s,mul_le_mul_of_nonneg_left q (pow_nonneg p0 (6+2*r))]

lemma Feasible.max_dot {n r m:ℕ} {A:Program n} {N P:ℝ} (F:Feasible A N P m r)
    (G:Fin n→Fin n→ℝ) (base:∀i j,|G i j|≤1) {d:ℕ} (dr:d≤r) (i j:Fin (countRows n d)):
    |grams G A.u A.k d i j|≤1:=by
  induction d with
  | zero=>exact base i j
  | succ d ih=>exact Nine.unitLift (F.cells d dr) (ih (by omega)) i j

lemma Feasible.ghost {n r m:ℕ} {A:Program n} {N P:ℝ} (F:Feasible A N P m r)
    (G:Fin n→Fin n→ℝ) (base:∀i j,|G i j|≤1) (bits:ℕ→Fin n→Option Bool) {B H:ℝ}
    (one:1≤H) (hot:ThermalResolution.heat H≤B) (t:ℕ) (cap:(t:ℝ)*(countRows n r:ℝ)≤H^2)
    (i:Fin (countRows n r)):
    |SeparableLogisticNestedPair.ghost B (1/H) (tags A.C A.f A.J bits r) (grams G A.u A.k r)
      (orbit (grams G A.u A.k r) (weights A.C A.f A.J A.D A.w r)) t i|≤1/(10*B):=by
  have bp:0≤B:=zero_le_one.trans (one.trans (ThermalResolution.above one hot))
  have tail:=ThermalResolution.tail one hot cap
  have nn:0≤(t:ℝ)*(countRows n r:ℝ):=by positivity
  apply (ghost_bound bp _ _ (F.max_dot G base le_rfl) _ t i).trans
  nlinarith only [tail,mul_nonneg nn (Real.exp_pos (-(B*(1/H)))).le]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

structure Layout (I:Type) where
  low:I→ℝ
  high:I→ℝ
  r:ℕ
  C:ℕ
  N:ℕ
  m:ℕ
  P:ℝ
  s:ℝ
  q:ℕ→ℝ
  f:ℕ→ℕ

variable {I:Type} (L:Layout I)
def Layout.J (j:ℕ):=sweepLength (L.q j)
def Layout.Cj (j:ℕ):=blocks L.C L.J j
def Layout.sj (j:ℕ):=L.s+(j:ℝ)
def Layout.α:=1/(10^6*(L.N:ℝ))
abbrev Layout.Axis:=I ⊕ (Σ j:Fin L.r,Nine.LocalAxis (L.Cj j) (L.J j))
def Layout.lo:L.Axis→ℝ:=Sum.elim L.low (fun z=>Nine.lower (L.q z.1) z.2)
def Layout.hi:L.Axis→ℝ:=Sum.elim L.high (fun z=>Nine.upper (L.q z.1) z.2)
abbrev Layout.X:=Set.Icc L.lo L.hi

def Layout.coords (x:L.X) (i:Fin L.r):Nine.Local (L.Cj i) (L.J i) (L.q i):=
  ⟨fun a=>x.val (.inr ⟨i,a⟩),fun a=>x.property.1 (.inr ⟨i,a⟩),fun a=>x.property.2 (.inr ⟨i,a⟩)⟩
def Layout.dial (x:L.X) (j:ℕ) (h i:ℕ) (b:Bool):=if p:j<L.r then Nine.knob (L.coords x ⟨j,p⟩) h i b else 0
def Layout.tilt (x:L.X) (j:ℕ):Tilt:=if p:j<L.r then Nine.tiltAt (L.sj j) (L.coords x ⟨j,p⟩) else ⟨0,0⟩
def Layout.fee (x:L.X) (j:ℕ):ℝ:=if p:j<L.r then Nine.fee (L.coords x ⟨j,p⟩) else 0

def Layout.model {n:ℕ} (x:L.X) (w:ℕ→Fin n→ℝ) (income:ℕ→ℝ):Program n where
  C:=L.C
  f:=L.f
  J:=L.J
  D:=design income (L.tilt x) (L.fee x) L.q L.α (L.dial x)
  w:=w
  k:=L.fee x
  u:=L.tilt x
  q:=L.q
  s:=L.sj

structure Physical (L:Layout I):Prop where
  price:10^6≤L.P
  base:4≤L.s
  Nbig:1000≤L.N
  age:(L.N:ℝ)≤L.s
  affordable:(L.N:ℝ)≤L.P
  cost:L.P≤(L.N:ℝ)^6
  memory:(12*(L.m+4*L.r))^2≤L.N
  sched:∀j<L.r,1000≤L.q j ∧ L.q j≤L.P ∧ L.sj j≤L.P
  sep:∀j,j+1<L.r→10^12*L.q j≤L.q (j+1)
  groups:0<L.C
  order:StrictMono L.f

variable {L}
lemma Physical.hardware (Z:Physical L) (x:L.X) {i:ℕ} (ir:i<L.r):
    Hardware (L.tilt x i) (L.fee x i) (L.sj i) (L.q i):=by
  simp only [Layout.tilt,Layout.fee,dite_eq_left ir]
  exact Nine.knobs (by dsimp [Layout.sj];linarith only [Z.base,Nat.cast_nonneg i (α:=ℝ)]) (Z.sched i ir).1 _

lemma Physical.construct (Z:Physical L) {n:ℕ} (x:L.X) (w:ℕ→Fin n→ℝ) (income:ℕ→ℝ)
    (nn:∀t i,0≤w t i)
    (bill:∀h<L.C,income (L.C-1-h)=cumulative w (L.f (h+1))-cumulative w (L.f h))
    (low:∀h<L.C,1/L.P^L.m≤ income h) (high:∀h<L.C,income h≤25):
    Feasible (L.model x w income) L.N L.P L.m L.r:=by
  let A:=L.model x w income
  have funded'(j:ℕ)(jr:j<L.r):Funded (A.D j) L.α L.P (L.Cj j) (L.m+4*j):=by
    apply (funded income (L.tilt x) (L.fee x) L.q L.sj (L.dial x)
      Z.price Z.affordable Z.cost Z.Nbig low high j (fun i hi=>Z.hardware x (by omega))
      (fun i hi=>Z.sep i (by omega)) (by simpa [Layout.sj] using Z.base)
      (fun i _=>by simp [Layout.sj,Nat.cast_succ];ring)
      (le_trans (Nat.pow_le_pow_left (by omega) 2) Z.memory)
      (fun i hi=>⟨(Z.sched i (by omega)).2.2,(Z.sched i (by omega)).2.1⟩)
      (fun i hi h _ v b=>by simp only [Layout.dial,dite_eq_left (show i<L.r by omega)];exact Nine.coord ..)).1
  refine ⟨by exact_mod_cast (show 0<L.N by have:=Z.Nbig;omega),by linarith only [Z.price],Z.groups,Z.order,nn,
    fun _=>bill,fun j _=>design_len ..,fun j _=>design_gain ..,fun j h=>Z.hardware x h,?_,?_,
    fun j h=>Z.sep j h,funded',fun j _ i _=>rfl⟩
  · intro j _
    change (L.N:ℝ)≤L.s+(j:ℝ)
    linarith only [Z.age,Nat.cast_nonneg j (α:=ℝ)]
  · intro j _
    change L.s+((j+1:ℕ):ℝ)=L.s+(j:ℝ)+1
    push_cast;ring

lemma Layout.coord_cont (L:Layout I) (j:Fin L.r):Continuous (fun x:L.X=>L.coords x j):=by
  have val(a:L.Axis):Continuous (fun x:L.X=>x.val a):=(continuous_apply a).comp continuous_subtype_val
  exact (continuous_pi (fun a=>val (.inr ⟨j,a⟩))).subtype_mk _

lemma Physical.regular (Z:Physical L) {n:ℕ} {w:L.X→ℕ→Fin n→ℝ} {income:L.X→ℕ→ℝ}
    (src:∀t i,Continuous (fun x=>w x t i)) (inc:∀h,Continuous (fun x=>income x h)):
    Regular (fun x=>L.model x (w x) (income x)) L.C L.f L.J:=by
  have ctrl(i:ℕ):Nine.ContinuousTilt (fun x:L.X=>L.tilt x i) (fun x:L.X=>L.fee x i):=by
    by_cases live:i<L.r
    · let j:Fin L.r:=⟨i,live⟩
      have val(a:Nine.LocalAxis (L.Cj i) (L.J i)):
          Continuous (fun x:L.X=>(L.coords x j).val a):=(Nine.local_cont a).comp (L.coord_cont j)
      have den(x:L.X):0<L.sj i+(L.coords x j).val (.inl 0) ∧ 0<L.sj i+(L.coords x j).val (.inl 1):=by
        have a:(0:ℝ)≤(L.coords x j).val (.inl 0):=(L.coords x j).property.1 (.inl 0)
        have b:(0:ℝ)≤(L.coords x j).val (.inl 1):=(L.coords x j).property.1 (.inl 1)
        dsimp only [Layout.sj]
        constructor <;> linarith only [Z.base,a,b,Nat.cast_nonneg i (α:=ℝ)]
      simp only [Layout.tilt,Layout.fee,dite_eq_left live]
      exact ⟨continuous_const.div (continuous_const.add (val (.inl 0))) (fun x=>(den x).1.ne'),
        continuous_const.div (continuous_const.add (val (.inl 1))) (fun x=>(den x).2.ne'),val (.inl 2),
        fun x=>by simpa only [Layout.fee,dite_eq_left live] using lt_of_le_of_lt (Z.hardware x live).rates.2.1 (by norm_num : (1:ℝ)/4<1)⟩
    · simp only [Layout.tilt,Layout.fee,dite_eq_right live]
      exact ⟨continuous_const,continuous_const,continuous_const,by intro;norm_num⟩
  have d(i h j:ℕ)(b:Bool):Continuous (fun x:L.X=>L.dial x i h j b):=by
    by_cases live:i<L.r
    · simp only [Layout.dial,dite_eq_left live]
      exact (Nine.knob_cont ..).comp (L.coord_cont ⟨i,live⟩)
    · simp only [Layout.dial,dite_eq_right live];exact continuous_const
  exact ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,src,continuous_design L.α inc d ctrl,ctrl⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
open SeparableLogisticBoxInverse (odds)
noncomputable section

def birthDate (C:ℕ) (f J:ℕ→ℕ) (l h j:ℕ) (b:Bool):=Nine.properDate (clock f J l) (blocks C J l) (J l) h j b

def goal {n:ℕ} (A:Program n) (N B:ℝ) (r l h j:ℕ) (b:Bool) (e:ℝ):=
  let S:=(A.suffix l).tail
  let d:=r-l-1
  let t:=birthDate A.C A.f A.J l h j b
  (odds ((A.D l).amount h j b)/B-e-drift S t d)/(multiplier S d*width (A.D l) (1/(10^6*N)) h)

lemma Feasible.goal {n m r l h j:ℕ} {A:Program n} {N P:ℝ} (F:Feasible A N P m r) (lr:l<r)
    (large:4≤P) {B H e:ℝ} (heat:P^(m+4*r+6)≤H) (hot:ThermalResolution.heat H≤B)
    (err:|e|≤1/(10*B)) (hc:h<blocks A.C A.J l) (jc:j<A.J l) (b:Bool):goal A N B r l h j b e∈Set.Icc 0 1:=by
  let d:=r-l-1
  let S:=A.suffix l
  have bd:l+(d+1)≤r:=by dsimp only [d];omega
  have g:Feasible S N P (m+4*l) (d+1):=F.suffix bd
  have len:(S.D 0).length=A.J l:=F.len l lr
  have j':j<(S.D 0).length:=len ▸ jc
  have temp:P^((m+4*l)+6)≤H:=(pow_le_pow_right₀ (show 1≤P by linarith only [large]) (show m+4*l+6≤m+4*r+6 by omega)).trans heat
  have a:=(g.birth_target large hc j' b temp hot err).1
  rw [len] at a
  exact a

lemma Regular.goal {X:Type*} [TopologicalSpace X] {n C:ℕ} {A:X→Program n} {f J:ℕ→ℕ}
    (R:Regular A C f J) {N P:ℝ} {r m l h j:ℕ} (F:∀x,Feasible (A x) N P m r) (lr:l<r)
    (hc:h<blocks C J l) (jc:j<J l) (b:Bool) (B:ℝ) {e:X→ℝ} (ce:Continuous e):
    Continuous (fun x=>Tower.goal (A x) N B r l h j b (e x)):=by
  let d:=r-l-1
  have bd:l+(d+1)≤r:=by dsimp only [d];omega
  have good(x:X):Feasible ((A x).suffix l).tail N P (m+4*l+4) d:=((F x).suffix bd).tail
  have widthpos(x:X):0<width ((A x).D l) (1/(10^6*N)) h:=by
    have res:=(F x).funds l lr
    apply (div_pos (by norm_num : (0:ℝ)<4) (pow_pos (F x).price _)).trans_le
    apply res.width;simpa only [R.count,R.length] using hc
  have dose(x:X):0<((A x).D l).amount h j b ∧ ((A x).D l).amount h j b<1:=by
    have res:=(F x).funds l lr
    have w:=res.active h (by simpa only [R.count,R.length] using hc) j (by rw [(R.sched l).length];exact jc) b
    exact ⟨(one_div_pos.mpr (pow_pos (F x).price _)).trans_le w.1,w.2.trans_lt (by norm_num)⟩
  have Z:=(R.suffix l).tail
  unfold Tower.goal
  simp only [R.count,R.time,R.length]
  apply (((Nine.oddsC ((R.sched l).amount h j b) dose).div_const B).sub ce).sub (Z.drift (birthDate C f J l h j b) d) |>.div ((Z.product d).mul (Nine.widthC (R.sched l) _ _))
  intro x
  exact (mul_pos (by linarith only [(good x).retention.1] : 0<multiplier ((A x).suffix l).tail d) (widthpos x)).ne'

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
