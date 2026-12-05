import LongTails.Proofs.SeparableLogisticTower.System
import LongTails.Proofs.SeparableLogisticNestedLifts.Nominal
import LongTails.Proofs.SeparableLogisticNestedLifts.Execution

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

lemma tail_suffix {n:ℕ} (A:Program n) (l:ℕ):(A.suffix l).tail=A.suffix (l+1):=by
  simp only [Program.suffix,Program.tail,clock,blocks,weights,Nat.add_assoc,Nat.add_comm 1,Nat.add_zero]
  rfl

lemma cast_matrix {a b:ℕ} (E:a=b) (G:Fin b→Fin b→ℝ) (u:Tilt) (k:ℝ) (i j:Fin (a+2)):
    matrix u k (fun i j=>G (Fin.cast E i) (Fin.cast E j)) i j=
      matrix u k G (Fin.cast (congrArg (fun t:ℕ=>t+2) E) i) (Fin.cast (congrArg (fun t:ℕ=>t+2) E) j):=by
  subst b;rfl

lemma suffix_gram {n:ℕ} (A:Program n) (G:Fin n→Fin n→ℝ) (b d:ℕ) (i j:Fin (countRows (countRows n b) d)):
    grams (grams G A.u A.k b) (A.suffix b).u (A.suffix b).k d i j=
    grams G A.u A.k (b+d) (Fin.cast (rows_add n b d) i) (Fin.cast (rows_add n b d) j):=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    simp only [grams,Program.suffix,Nat.add_succ]
    have inner:grams (grams G A.u A.k b) (fun j=>A.u (b+j)) (fun j=>A.k (b+j)) d=
        fun i j=>grams G A.u A.k (b+d) (Fin.cast (rows_add n b d) i) (Fin.cast (rows_add n b d) j):=by
      funext i j;exact ih i j
    rw [inner];exact cast_matrix _ _ _ _ _ _

lemma orbit_rename {n v:ℕ} (E:n=v) (G:Fin v→Fin v→ℝ) (w:ℕ→Fin v→ℝ) (t:ℕ) (i:Fin n):
    orbit (fun a b=>G (Fin.cast E a) (Fin.cast E b)) (fun t a=>w t (Fin.cast E a)) t i=orbit G w t (Fin.cast E i):=by
  subst v;rfl

lemma suffix_orbit {n:ℕ} (A:Program n) (G:Fin n→Fin n→ℝ) (b d t:ℕ) (i:Fin (countRows (countRows n b) d)):
    let Q:=A.suffix b
    orbit (grams (grams G A.u A.k b) Q.u Q.k d) (weights Q.C Q.f Q.J Q.D Q.w d) t i=
      orbit (grams G A.u A.k (b+d)) (weights A.C A.f A.J A.D A.w (b+d)) t (Fin.cast (rows_add n b d) i):=by
  intro Q
  rw [show grams (grams G A.u A.k b) Q.u Q.k d=
    fun i j=>grams G A.u A.k (b+d) (Fin.cast (rows_add n b d) i) (Fin.cast (rows_add n b d) j) from funext (fun i=>funext (suffix_gram A G b d i))]
  rw [show weights Q.C Q.f Q.J Q.D Q.w d=fun s j=>weights A.C A.f A.J A.D A.w (b+d) s (Fin.cast (rows_add n b d) j)
    from funext (fun s=>funext (suffix_weights A b d s))]
  exact orbit_rename ..

lemma rename_layer {n v:ℕ} (E:n=v) {G:ℕ→Fin v→ℝ} {C:ℕ} {f:ℕ→ℕ} {D:Schedule} {u:Tilt} {k:ℝ}
    (L:Layer f C D G u k):Layer f C D (fun t a=>G t (Fin.cast E a)) u k:=by subst v;exact L

lemma stage_suffix {n r:ℕ} (A:Program n)
    (stages':∀j<r,Layer (clock A.f A.J j) (blocks A.C A.J j) (A.D j) (weights A.C A.f A.J A.D A.w j) (A.u j) (A.k j))
    (b d:ℕ) (h:b+d<r):
    let Q:=A.suffix b
    Layer (clock Q.f Q.J d) (blocks Q.C Q.J d) (Q.D d) (weights Q.C Q.f Q.J Q.D Q.w d) (Q.u d) (Q.k d):=by
  intro Q
  rw [show weights Q.C Q.f Q.J Q.D Q.w d=fun s j=>weights A.C A.f A.J A.D A.w (b+d) s (Fin.cast (rows_add n b d) j)
    from funext (fun s=>funext (suffix_weights A b d s))]
  dsimp only [Q,Program.suffix]
  rw [clock_add,blocks_add]
  exact rename_layer _ (stages' _ h)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
open SeparableLogisticBoxInverse (odds)
noncomputable section

lemma entry {n C h j:ℕ} {f:ℕ→ℕ} {D:Schedule} {w:ℕ→Fin n→ℝ} {u:Tilt} {k:ℝ}
    (A:Layer f C D w u k) (G:Fin n→Fin n→ℝ) (hc:h<C) (jc:j<D.length) (b:Bool):
    orbit (matrix u k G) (extended f C D w) (Nine.properDate f C D.length h j b) (Nine.row b)=Nine.activeTarget D h j b:=by
  let H:=C-1-h
  let d:=2*D.length-1-Nine.digitOf j b
  obtain ⟨dc,idx,side⟩:=Nine.reflected jc b
  change d<2*D.length at dc
  change D.length-1-d/2=j at idx
  change decide (d%2=1)=b at side
  have val:=A.readPair G (show H<C by dsimp only [H];omega) dc.le
  change orbit (matrix u k G) (extended f C D w) _ (Nine.row b)=_
  rw [show Nine.properDate f C D.length h j b=edge f (2*D.length) H+d from rfl,val]
  have eq:D.during (C-1-H) d=D.pre h j b:=by
    rw [Schedule.during,ite_eq_left dc,idx,side,show C-1-H=h by dsimp only [H];omega]
  rw [eq]
  cases b
  · exact D.entryRead h j false
  · exact D.entryRead h j true

lemma suffix_eq {n b d r:ℕ} (A:Program n) (G:Fin n→Fin n→ℝ) (t:ℕ) (i:Fin (countRows (countRows n b) d))
    (j:Fin (countRows n r)) (eq:b+d=r) (ij:i.val=j.val):
    let Q:=A.suffix b
    orbit (grams (grams G A.u A.k b) Q.u Q.k d) (weights Q.C Q.f Q.J Q.D Q.w d) t i=
      orbit (grams G A.u A.k r) (weights A.C A.f A.J A.D A.w r) t j:=by
  subst r
  intro Q
  rw [suffix_orbit]
  have idx:Fin.cast (rows_add n b d) i=j:=Fin.ext ij
  rw [idx]

lemma correct_contact {I:Type} {L:Layout I} {n:ℕ} {V:Family L n} (Z:Certified V) {x:L.X}
    {root:L.X→I→ℝ} (fix:joint V root x=x.val) (fp:0<L.f 0) (seed:cumulative (V.w x) (L.f 0)=L.s)
    (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    let A:=V.A x
    let t:=finalDate L.C L.f L.J L.r l h j b
    let i:=finalRow n L.r l l.isLt b
    orbit (grams (V.G x) A.u A.k L.r) (weights L.C L.f L.J A.D (V.w x) L.r) t i+V.error x t i=
      odds ((A.D l).amount h j b)/V.B:=by
  intro A t i
  let B:=A.suffix l
  let q:=A.suffix (l+1)
  let d:=L.r-(l:ℕ)-1
  let t₀:=birthDate L.C L.f L.J l h j b
  let e:=V.error x t i
  let i₀:Fin (countRows n ((l:ℕ)+1)):=Nine.row b
  have sum:(l:ℕ)+1+d=L.r:=by dsimp only [d];have:=l.isLt;omega
  have F:=Z.feasible x
  have len:(A.D l).length=L.J l:=F.len l l.isLt
  have lt':j.val<(A.D l).length:=by rw [len];exact j.isLt
  have born:=(entry (stages Z fix fp seed l l.isLt) (grams (V.G x) A.u A.k l) h.isLt lt' b)
  rw [len] at born
  change orbit (grams (V.G x) A.u A.k ((l:ℕ)+1)) q.w t₀ i₀=Nine.activeTarget (A.D l) h j b at born
  have clocked:=birth (ordered Z.layout.order L.J l) h.isLt j.isLt b
  have live:t₀<q.f q.C:=clocked.2.1
  have timeline:=replay q.D q.w q.u q.k (grams (V.G x) A.u A.k ((l:ℕ)+1)) i₀ live d
    (fun v vc=>F.len ((l:ℕ)+1+v) (by omega)) (fun v vc=>stage_suffix A (stages Z fix fp seed) _ v (by omega))
  rw [born,dose_fixed fix l h j b] at timeline
  have loc:(index i₀ d).val=i.val:=by
    rw [index_number];dsimp only [i,i₀,finalRow,Nine.row]
    cases b <;> simp [d]
    omega
  have mv:=suffix_eq A (V.G x) t (index i₀ d) i sum loc
  change orbit _ _ t _=_ at timeline
  have eq:=mv.symm.trans timeline
  change orbit _ (weights A.C A.f A.J A.D A.w L.r) t i+e=_
  rw [eq]
  have sr:(l:ℕ)+(d+1)≤L.r:=by omega
  have BF:Feasible B L.N L.P (L.m+4*l) (d+1):=F.suffix sr
  have temp:L.P^(L.m+4*l+6)≤V.H:=(pow_le_pow_right₀ (show 1≤L.P by linarith only [Z.layout.price])
    (show L.m+4*l+6≤L.m+4*L.r+6 by have:=l.isLt;omega)).trans Z.heat
  have tc:t<clock L.f L.J L.r (L.Cj L.r):=final_live Z.layout.order l.isLt h.isLt j.isLt b (fun v vc=>F.length vc)
  have sat:=(BF.birth_target (by linarith only [Z.layout.price]) h.isLt lt' b temp Z.hot (Z.budget x tc.le i)).2
  change compose _ _ (_*((odds ((A.D l).amount h j b)/V.B-e-drift B.tail _ d)/_)) d+e=_ at sat
  have blen:(B.D 0).length=L.J l:=len
  rw [blen] at sat
  change compose (fun v=>(q.u v).unit (q.k v)) (shift q.C q.f q.J q.D q.w q.u q.k t₀) (_*_) d+e=_
  rw [show q=B.tail from (tail_suffix A l).symm]
  exact sat

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

lemma date_succ {C r l h j:ℕ} (f J:ℕ→ℕ) (lr:l<r) (b:Bool):finalDate C f J (r+1) l h j b=
    stamp (clock f J r) (blocks C J r) (2*J r) (finalDate C f J r l h j b):=by
  let d:=r-l-1
  have eq:r+1-l-1=d+1:=by dsimp only [d];omega
  have sum:l+1+d=r:=by dsimp only [d];omega
  simp only [finalDate,eq,inherited,clock_add,blocks_add]
  rw [sum]

lemma row_succ {n r l:ℕ} (lr:l<r) (b:Bool):
    finalRow n (r+1) l (by omega) b=(finalRow n r l lr b).succ.succ:=by
  apply Fin.ext
  change 2*(r+1-l-1)+(if b then 0 else 1)=2*(r-l-1)+(if b then 0 else 1)+1+1
  omega

inductive Event {n:ℕ} (A:Program n) (bits:ℕ→Fin n→Option Bool) (r t:ℕ) (i:Fin (countRows n r)):Prop where
| zero (time:t=0) (mass:weights A.C A.f A.J A.D A.w r t i=1/2) (kind:tags A.C A.f A.J bits r t i=none)
| off (mass:weights A.C A.f A.J A.D A.w r t i=0) (kind:tags A.C A.f A.J bits r t i=some false)
| on (l:Fin r) (h:Fin (blocks A.C A.J l)) (j:Fin (A.J l)) (b:Bool)
    (time:t=finalDate A.C A.f A.J r l h j b) (row:i=finalRow n r l l.isLt b)
    (mass:weights A.C A.f A.J A.D A.w r t i=(A.D l).amount h j b) (kind:tags A.C A.f A.J bits r t i=none)

lemma events {n r:ℕ} (A:Program n) (bits:ℕ→Fin n→Option Bool) (M:StrictMono A.f) (fp:0<A.f 0)
    (length:∀j<r,(A.D j).length=A.J j) (pos:∀j<r,0<A.J j)
    (t:ℕ) (live:t<clock A.f A.J r (blocks A.C A.J r))
    (i:Fin (countRows n r)) (extra:i.val<2*r):Event A bits r t i:=by
  induction r generalizing t with
  | zero=>omega
  | succ r ih=>
    let f:=clock A.f A.J r
    let C:=blocks A.C A.J r
    let D:=A.D r
    let W:=weights A.C A.f A.J A.D A.w r
    let bits':=tags A.C A.f A.J bits r
    have len:D.length=A.J r:=length r (by omega)
    have jp:0<A.J r:=pos r (by omega)
    have fp':0<f 0:=by rw [show f 0=A.f 0 from origin ..];exact fp
    have order:StrictMono f:=ordered M A.J r
    change t<StackClock.next f (2*A.J r) (C*(2*A.J r)) at live
    rw [boundary _ _ _ (by omega),←len] at live
    rcases Nine.clock_split order C D.length live with ⟨s,sc,eq⟩|⟨h,hc,j,jc,b,eq⟩
    · have act:=Nine.stamped_actions order C D W bits' sc fp'
      have wm:weights A.C A.f A.J A.D A.w (r+1) t=join (if s=0 then 1/2 else 0) (if s=0 then 1/2 else 0) (W s):=eq ▸ act.1
      have kc:tags A.C A.f A.J bits (r+1) t=join (if s=0 then none else some false) (if s=0 then none else some false) (bits' s):=by
        change Nine.tag f C (A.J r) bits' t=_;rw [eq,←len];exact act.2
      have zero(s0:s=0):t=0:=by rw [s0] at eq; simpa only [stamp,ite_eq_left fp'] using eq
      change Fin (countRows n r+2) at i
      by_cases small:i.val<2
      · have p:i=0 ∨ i=1:=by apply Or.imp Fin.ext Fin.ext;change i.val=0 ∨ i.val=1;omega
        by_cases s0:s=0
        · have a:=zero s0
          refine Event.zero a ?_ ?_ <;> rw [ite_eq_left s0] at wm kc <;> rcases p with rfl|rfl
          all_goals first | exact congrFun wm _ | exact congrFun kc _
        · refine Event.off ?_ ?_ <;> rw [ite_eq_right s0] at wm kc <;> rcases p with rfl|rfl
          all_goals first | exact congrFun wm _ | exact congrFun kc _
      · let v:Fin (countRows n r):=⟨i.val-2,by have:=i.isLt;omega⟩
        have id:i=v.succ.succ:=by apply Fin.ext;change i.val=i.val-2+1+1;omega
        have ex:v.val<2*r:=by change i.val-2<2*r;omega
        have prev:=ih (fun j h=>length j (by omega)) (fun j h=>pos j (by omega)) s sc v ex
        have a:weights A.C A.f A.J A.D A.w (r+1) t i=W s v:=by rw [id,wm];rfl
        have k:tags A.C A.f A.J bits (r+1) t i=bits' s v:=by rw [id,kc];rfl
        cases prev with
        | zero st amt bit=>exact Event.zero (zero st) (a.trans amt) (k.trans bit)
        | off amt bit=>exact Event.off (a.trans amt) (k.trans bit)
        | on l h j b st rr amt bit=>
          refine Event.on ⟨l.val,by have:=l.isLt;omega⟩ h j b ?_ ?_ (a.trans amt) (k.trans bit)
          · rw [date_succ _ _ l.isLt,←st,←len];exact eq
          · exact id.trans ((congrArg (fun a:Fin (countRows n r)=>a.succ.succ) rr).trans (row_succ l.isLt b).symm)
    · have sc:j<A.J r:=len ▸ jc
      have live':t=birthDate A.C A.f A.J r h j b:=by change t=Nine.properDate f C (A.J r) h j b;rw [←len];exact eq
      have aw:=Nine.proper_actions order C D W bits' hc jc b
      have wm:weights A.C A.f A.J A.D A.w (r+1) t=Nine.injection b (D.amount h j b) 0:=eq ▸ aw.1
      have kc:tags A.C A.f A.J bits (r+1) t=Nine.injection b none (some false):=by
        change Nine.tag f C (A.J r) bits' t=_;rw [eq,←len];exact aw.2
      change Fin (countRows n r+2) at i
      have am:weights A.C A.f A.J A.D A.w (r+1) t i=if i=Nine.row b then D.amount h j b else 0:=(congrFun wm i).trans (Nine.pick b _ _ i)
      have ki:tags A.C A.f A.J bits (r+1) t i=if i=Nine.row b then none else some false:=(congrFun kc i).trans (Nine.pick b _ _ i)
      by_cases paid:i=Nine.row b
      · refine Event.on ⟨r,by omega⟩ ⟨h,hc⟩ ⟨j,sc⟩ b ?_ ?_ ?_ ?_
        · simpa only [finalDate,show r+1-r-1=0 by omega,inherited] using live'
        · rw [paid];apply Fin.ext;cases b <;> simp [Nine.row,finalRow]
        · exact am.trans (ite_eq_left paid)
        · exact ki.trans (ite_eq_left paid)
      · exact Event.off (am.trans (ite_eq_right paid)) (ki.trans (ite_eq_right paid))

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
open SeparableLogisticBoxInverse (odds)
noncomputable section

lemma end_extra {n r:ℕ} (A:Program n) (G:Fin n→Fin n→ℝ)
    (len:∀j<r,(A.D j).length=A.J j)
    (stage:∀j<r,Layer (clock A.f A.J j) (blocks A.C A.J j) (A.D j) (weights A.C A.f A.J A.D A.w j) (A.u j) (A.k j))
    (i:Fin (countRows n r)) (extra:i.val<2*r):
    orbit (grams G A.u A.k r) (weights A.C A.f A.J A.D A.w r) (clock A.f A.J r (blocks A.C A.J r)) i=0:=by
  induction r with
  | zero=>omega
  | succ r ih=>
    let f:=clock A.f A.J r
    let c:=blocks A.C A.J r
    let D:=A.D r
    let u:=A.u r
    let k:=A.k r
    have L:=stage r (by omega)
    have frac:D.length=A.J r:=len r (by omega)
    have pos:0<D.length:=L.length
    have z:=L.enter (grams G A.u A.k r) c le_rfl
    rw [Nat.sub_self] at z
    change orbit _ _ (StackClock.next f (2*A.J r) (c*(2*A.J r))) i=0
    rw [←frac,boundary _ _ _ (by omega)]
    change orbit _ _ (edge f (2*(A.D r).length) c) i=0
    refine (congrFun z i).trans ?_
    let old:=orbit (grams G A.u A.k r) (weights A.C A.f A.J A.D A.w r) (f c)
    change full u k ⟨0,0⟩ old i=0
    change Fin (countRows n r+2) at i
    by_cases small:i.val<2
    · have two:i=0 ∨ i=1:=by apply Or.imp Fin.ext Fin.ext;change i.val=0 ∨ i.val=1;omega
      rcases two with rfl|rfl <;> rfl
    · let j:Fin (countRows n r):=⟨i.val-2,by have:=i.isLt;omega⟩
      have id:i=j.succ.succ:=by apply Fin.ext;change i.val=i.val-2+1+1;omega
      have ex:j.val<2*r:=by change i.val-2<2*r;omega
      have prev:old j=0:=ih (fun i h=>len i (by omega)) (fun i h=>stage i (by omega)) j ex
      rw [id];change u.unit k*old j+u.correction k 0 0=0;rw [prev];simp [Tilt.correction]

variable {I:Type} {L:Layout I} {n:ℕ} {V:Family L n} {x:L.X}

lemma uniform_angles (Z:Certified V) (x:L.X) (i:Fin (countRows n L.r)) (extra:i.val<2*L.r)
    (a:Fin (countRows n L.r)) (ne:a≠i):grams (V.G x) (V.A x).u (V.A x).k L.r a i≤ -(1/(2*L.P^2)):=by
  let Q:ℕ→ℝ:=fun j=>match j with | 0=>1 | j+1=>L.q j
  let S:ℕ→ℝ:=fun j=>match j with | 0=>2 | j+1=>L.sj j
  have base(j:ℕ)(jr:j≤L.r):1≤Q j ∧ Q j≤L.P ∧ 2≤S j ∧ S j≤L.P:=by
    cases j with
    | zero=>change (1:ℝ)≤1 ∧ 1≤L.P ∧ (2:ℝ)≤2 ∧ 2≤L.P;exact ⟨le_rfl,by linarith only [Z.layout.price],le_rfl,by linarith only [Z.layout.price]⟩
    | succ j=>
      have d:=Z.layout.sched j jr
      exact ⟨by change 1≤L.q j;linarith only [d.1],d.2.1,
        by change 2≤L.s+(j:ℝ);linarith only [Z.layout.base,Nat.cast_nonneg j (α:=ℝ)],d.2.2⟩
  have rise(j:ℕ)(jc:j<L.r):S j≤S (j+1):=by
    cases j with
    | zero=>simp only [S,Layout.sj,Nat.cast_zero,add_zero];linarith only [Z.layout.base]
    | succ j=>change L.s+(j:ℝ)≤L.s+((j+1:ℕ):ℝ);push_cast;linarith
  have sep(j:ℕ)(jc:j<L.r):32*Q j≤Q (j+1):=by
    cases j with
    | zero=>change 32*1≤L.q 0;linarith only [(Z.layout.sched 0 jc).1]
    | succ j=>change 32*L.q j≤L.q (j+1);linarith only [Z.layout.sep j jc,(Z.layout.sched j (by omega)).1]
  have G:=all_angles (V.G x) (V.A x).u (V.A x).k Q S (fun j h=>(base j h).1) (fun j h=>(base j h).2.2.1)
    rise sep (fun j h=>Z.layout.hardware x h) i extra a ne
  have q:=base L.r le_rfl
  apply G.trans (neg_le_neg _)
  dsimp only [guard]
  apply one_div_le_one_div_of_le (by positivity [q.1,q.2.2.1])
  nlinarith only [mul_le_mul q.2.1 q.2.2.2 (by linarith only [q.2.2.1]) (by linarith only [Z.layout.price])]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
open SeparableLogisticBoxInverse (odds)
noncomputable section

variable {I:Type} {L:Layout I} {n:ℕ} {V:Family L n} {x:L.X} {root:L.X→I→ℝ}

def Layout.stop (L:Layout I):=clock L.f L.J L.r (L.Cj L.r)
def Family.action (V:Family L n) (x:L.X):=weights L.C L.f L.J (V.A x).D (V.w x) L.r
def Family.raw (V:Family L n) (x:L.X):=orbit (grams (V.G x) (V.A x).u (V.A x).k L.r) (V.action x)
def Family.mark (V:Family L n):=tags L.C L.f L.J V.bits L.r
def Family.agree (V:Family L n) (x:L.X) (t:ℕ) (i:Fin (countRows n L.r)):=
  SeparableLogisticPairExtension.Family.Agreement V.B (1/V.H) (V.action x t i) (V.raw x t i+V.error x t i) (V.mark t i)

lemma Certified.Hpos (Z:Certified V):4≤V.H:=by
  have p:4≤L.P:=by linarith only [Z.layout.price]
  exact p.trans ((show L.P≤L.P^(L.m+4*L.r+6) by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤L.P by linarith only [p]) (show 1≤L.m+4*L.r+6 by omega)).trans Z.heat)

lemma Certified.receipt_bounds (Z:Certified V) (x:L.X) (l:Fin L.r) (h:Fin (L.Cj l)) (j:Fin (L.J l)) (b:Bool):
    ((V.A x).D l).amount h j b∈Set.Icc (1/V.H) (1/4):=by
  have F:=Z.feasible x
  have v:=(F.funds l l.isLt).active h h.isLt j (by rw [F.len l l.isLt];exact j.isLt) b
  have small:L.P^(L.m+4*l+4)≤V.H:=(pow_le_pow_right₀ (show 1≤L.P by linarith only [Z.layout.price])
    (show L.m+4*l+4≤L.m+4*L.r+6 by have:=l.isLt;omega)).trans Z.heat
  exact ⟨(one_div_le_one_div_of_le (pow_pos F.price _) small).trans v.1,v.2⟩

lemma Certified.amountAt (Z:Certified V) (x:L.X) (fp:0<L.f 0)
    (paid₀:∀t<L.f L.C,∃i,1/L.P^L.m≤V.w x t i) {t:ℕ} (tc:t<L.stop):
    ∃i,1/L.P^(L.m+4*L.r)≤V.action x t i:=by
  have F:=Z.feasible x
  apply paid (show 1≤L.P by linarith only [Z.layout.price]) Z.layout.order fp paid₀ L.r (fun j h=>F.len j h) (fun j h=>F.length h) _ t tc
  intro j jc h hc v vc b
  have d:=(F.funds j jc).active h hc v vc b
  rw [show L.m+4*(j+1)=L.m+4*j+4 by omega];exact d.1

lemma extra_on (Z:Certified V) (fix:joint V root x=x.val) (fp:0<L.f 0) (seed:cumulative (V.w x) (L.f 0)=L.s)
    {t:ℕ} (tc:t<L.stop) (i:Fin (countRows n L.r)) (extra:i.val<2*L.r) (pos:0<V.action x t i):
    0≤V.raw x t i:=by
  have F:=Z.feasible x
  rcases events (V.A x) V.bits Z.layout.order fp F.len (fun j h=>F.length h) t tc i extra with ⟨rfl,_,_⟩|⟨amt,_⟩|⟨l,h,j,b,tm,idx,amt,_⟩
  · exact le_rfl
  · exact (not_lt_of_ge amt.le pos).elim
  · have measured:=correct_contact Z fix fp seed l h j b
    change V.raw x _ _+V.error x _ _=_ at measured
    have hit:V.raw x t i+V.error x t i=odds (((V.A x).D l).amount h j b)/V.B:=tm ▸ idx ▸ measured
    have v:=Z.receipt_bounds x l h j b
    have inv:=(ThermalResolution.inverse Z.Hpos Z.hot v.1 (v.2.trans (by norm_num)) (Z.budget x tc.le i)).2 v.2
    linarith only [hit,inv]

lemma safePrice {P H:ℝ} {m:ℕ} (big:4≤P) (heat:P^(m+6)≤H):
    2/H≤1/(2*P^2)*(1/P^m):=by
  have pp:0<P:=by linarith only [big]
  have h:0<H:=(pow_pos pp _).trans_le heat
  have p4:4≤P^4:=big.trans (by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤P by linarith only [big]) (show 1≤4 by decide))
  have prod:=mul_le_mul_of_nonneg_right p4 (mul_nonneg (pow_nonneg pp.le m) (sq_nonneg P))
  rw [pow_add] at heat
  field_simp
  nlinarith only [prod,heat]

lemma extra_guard (Z:Certified V) (fix:joint V root x=x.val) (fp:0<L.f 0) (seed:cumulative (V.w x) (L.f 0)=L.s)
    (paid₀:∀t<L.f L.C,∃i,1/L.P^L.m≤V.w x t i) {t:ℕ} (tc:t<L.stop)
    (i:Fin (countRows n L.r)) (extra:i.val<2*L.r) (off:V.action x t i=0):2/V.H≤V.raw x t i:=by
  have F:=Z.feasible x
  have p:=F.price
  have nn:∀s,∀i,0≤V.action x s i:=F.nonneg le_rfl
  have none:=end_extra (V.A x) (V.G x) F.len (stages Z fix fp seed) i extra
  change V.raw x L.stop i=0 at none
  obtain ⟨j,hit⟩:=Z.amountAt x fp paid₀ tc
  have paid':=hit.trans (Finset.single_le_sum (s:=Finset.univ) (fun a _=>nn t a) (Finset.mem_univ j))
  apply next_contact_guard (T:=L.stop) (δ:=0) tc (by positivity : 0≤1/(2*L.P^2))
    (fun _ _=>rfl) (fun s _=>nn s) (uniform_angles Z x i extra)
    (by rw [none];norm_num) (fun s sc h=>by simpa only [neg_zero] using extra_on Z fix fp seed sc i extra h) off
  rw [add_zero]
  exact (safePrice (by linarith only [Z.layout.price]) Z.heat).trans (mul_le_mul_of_nonneg_left paid' (by positivity))

lemma extra_agree (Z:Certified V) (fix:joint V root x=x.val) (fp:0<L.f 0) (seed:cumulative (V.w x) (L.f 0)=L.s)
    (paid₀:∀t<L.f L.C,∃i,1/L.P^L.m≤V.w x t i) {t:ℕ} (tc:t<L.stop)
    (i:Fin (countRows n L.r)) (extra:i.val<2*L.r):V.agree x t i:=by
  have F:=Z.feasible x
  have hh:1≤V.H:=by linarith only [Z.Hpos]
  have hb:=ThermalResolution.above hh Z.hot
  have bp:0<V.B:=by linarith only [hh,hb]
  rcases events (V.A x) V.bits Z.layout.order fp F.len (fun j h=>F.length h) t tc i extra with ⟨rfl,amt,tag⟩|⟨amt,tag⟩|⟨l,h,j,b,tm,idx,amt,tag⟩
  · change V.action x 0 i=1/2 at amt
    change V.mark 0 i=none at tag
    change SeparableLogisticPairExtension.Family.Agreement _ _ _ _ _
    rw [amt,tag]
    change 1/2=Real.sigmoid (-(V.B*(0+0)));simp [one_div]
  · change V.action x t i=0 at amt
    change V.mark t i=some false at tag
    have lo:=extra_guard Z fix fp seed paid₀ tc i extra amt
    change SeparableLogisticPairExtension.Family.Agreement _ _ _ _ _
    rw [amt,tag]
    refine ⟨rfl,?_⟩
    change 1/V.H≤V.raw x t i+V.error x t i
    have e:|V.error x t i|≤1/V.H:=(Z.budget x tc.le i).trans
      (one_div_le_one_div_of_le (zero_lt_one.trans_le hh) (by linarith only [hb,bp]))
    linarith only [lo,(abs_le.mp e).1,show 2/V.H=2*(1/V.H) by ring]
  · have q:=correct_contact Z fix fp seed l h j b
    change V.raw x _ _+V.error x _ _=_ at q
    have hit:V.raw x t i+V.error x t i=odds (((V.A x).D l).amount h j b)/V.B:=tm ▸ idx ▸ q
    change V.action x t i=((V.A x).D l).amount h j b at amt
    change V.mark t i=none at tag
    have v:=Z.receipt_bounds x l h j b
    have unit:((V.A x).D l).amount h j b∈Set.Ioo (0:ℝ) 1:=⟨(one_div_pos.mpr (zero_lt_one.trans_le hh)).trans_le v.1,v.2.trans_lt (by norm_num:(1:ℝ)/4<1)⟩
    change SeparableLogisticPairExtension.Family.Agreement _ _ _ _ _
    rw [amt,tag]
    change _=Real.sigmoid (-(V.B*(V.raw x t i+V.error x t i)))
    rw [hit];exact (LogisticUniformCollision.HighBox.inverse bp unit).symm

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
