import LongTails.Proofs.SeparableLogisticIntervals.DateTree
import LongTails.Proofs.SeparableLogisticIntervals.Packing
open scoped Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section
structure DateCount where
  n : ℕ
  T : ℕ
  m : ℝ
  C : ℝ
  dates : Finset ℕ
  total : ℕ→ℝ
  price : ℕ→ℕ→ℝ
  rank : Finset ℕ→ℕ
  mp : 0<m
  mono : Monotone total
  nonneg : ∀t,0≤total t
  member : ∀{t},t∈dates→t≤T
  live : ∀{s t},s<t→t≤T→m≤total t-total s
  price_one : ∀{s t},s<t→t≤T→1≤price s t
  rankCap : ∀A,rank A≤n
  skip : ∀{A t},A⊆dates→t∈A→least A<t→ rank (group (fun s v=>label m (total v-total s) (price s v)) A t)<rank A
  trace : ∀(a:ℕ→ℕ)(k t:ℕ),t∈dates→k≤n→(∀i<k,a i<t)→(∀i<k,a i∈dates)→
    (∀i,i+1<k→2*price (a i) t*(total t-total (a (i+1)))≤total t-total (a i))→
    (∑i∈Finset.range k,price (a i) t)≤C
namespace DateCount
variable (R:DateCount)
def dose (s t:ℕ):ℝ:=R.total t-R.total s
def key (s t:ℕ):Label:=label R.m (R.dose s t) (R.price s t)
lemma dose_min {s t:ℕ}(st:s<t)(time:t≤R.T):R.m≤R.dose s t:=R.live st time
def anchor (t i:ℕ):ℕ:=start R.key R.dates t i

def word (t i:ℕ):Label:=(record R.key R.dates t i).getD ⟨0,0,0⟩

lemma done {t:ℕ}(ht:t∈R.dates):R.anchor t R.n=t:=by
  classical
  apply terminate R.key ht R.rank _ (R.rankCap _)
  intro i active
  exact R.skip (sub R.key R.dates t i) (inside R.key ht i) active

lemma read {t:ℕ}(i:ℕ)(ne:R.anchor t i≠t):R.word t i=R.key (R.anchor t i) t:=by
  change ((if t=R.anchor t i then none else some _) : Option Label).getD _=_
  rw [ite_eq_right (Ne.symm ne)];rfl

lemma blank {t:ℕ}(i:ℕ)(eq:R.anchor t i=t):R.word t i=⟨0,0,0⟩:=by
  change ((if t=R.anchor t i then none else some _) : Option Label).getD _=_
  rw [ite_eq_left eq.symm];rfl

lemma nextSmall {t:ℕ}(ht:t∈R.dates)(i:ℕ)(active:R.anchor t i<t):
    32*((R.key (R.anchor t i) t).fee:ℝ)*R.dose (R.anchor t (i+1)) t≤R.dose (R.anchor t i) t:=by
  let A:=path R.key R.dates t i
  let s:=R.anchor t i
  let r:=R.anchor t (i+1)
  have tg:=inside R.key ht (i+1)
  have rg:r∈group R.key A t:=least_mem ⟨t,tg⟩
  have rk:=groupKey (Rkey:=R.key) active rg
  have rt:r≤t:=starts_le R.key ht (i+1)
  have time: t≤R.T:=R.member ht
  have w:=width R.mp (R.dose_min rk.1 (rt.trans time)) (R.dose_min active time)
    (R.price_one rk.1 (rt.trans time)) rk.2
  change 32*((R.key s r).fee:ℝ)*(R.dose s t-R.dose s r)≤R.dose s t at w
  rw [show R.key s r=R.key s t from rk.2] at w
  convert w using 2
  dsimp [dose];ring

lemma prices {t:ℕ}(ht:t∈R.dates){k:ℕ}(active:∀i<k,R.anchor t i<t):
    (∑i∈Finset.range k,R.price (R.anchor t i) t)≤R.C:=by
  have time:t≤R.T:=R.member ht
  have kn:k≤R.n:=by by_contra! h;have z:=active R.n h;rw [R.done ht] at z;omega
  apply R.trace _ _ _ ht kn active (fun i _=>sub R.key R.dates t i (least_mem ⟨t,inside R.key ht i⟩))
  intro i next
  have ai:=active i (by omega)
  have w:=R.nextSmall ht i ai
  have nn:0≤R.dose (R.anchor t (i+1)) t:=sub_nonneg.mpr (R.mono (starts_le R.key ht (i+1)))
  have h:=mul_le_mul_of_nonneg_right (roundFee (R.price_one ai time)).1 nn
  change 2*R.price (R.anchor t i) t*R.dose (R.anchor t (i+1)) t≤R.dose (R.anchor t i) t
  change 32*((feeOf (R.price (R.anchor t i) t)):ℝ)*R.dose (R.anchor t (i+1)) t≤_ at w
  nlinarith only [w,h,mul_nonneg (Nat.cast_nonneg (feeOf (R.price (R.anchor t i) t))) nn]
lemma fees {t:ℕ}(ht:t∈R.dates):
    ∑i∈Finset.range R.n,(R.word t i).fee≤⌈2*R.C⌉₊:=by
  let n:=R.n
  have existsStop:∃i,R.anchor t i=t:=⟨n,R.done ht⟩
  let k:=Nat.find existsStop
  have kn:k≤n:=Nat.find_min' existsStop (R.done ht)
  have early(i:ℕ)(ik:i<k):R.anchor t i<t:=lt_of_le_of_ne (starts_le R.key ht i) (Nat.find_min existsStop ik)
  have late(i:ℕ)(ki:k≤ i):R.anchor t i=t:=le_antisymm (starts_le R.key ht i)
    (calc t = R.anchor t k := (Nat.find_spec existsStop).symm
      _ ≤ R.anchor t i := starts_mono R.key ht ki)
  have cap:∑i∈Finset.range k,R.price (R.anchor t i) t≤R.C:=R.prices ht early
  have each i (ik:i∈Finset.range k):((R.word t i).fee:ℝ)≤2*R.price (R.anchor t i) t:=by
    have h:=early i (Finset.mem_range.mp ik)
    rw [R.read i h.ne]
    exact (roundFee (R.price_one h (R.member ht))).2
  have sum:=Finset.sum_le_sum each
  rw [←Finset.mul_sum] at sum
  have bd: (∑i∈Finset.range k,((R.word t i).fee:ℝ))≤2*R.C:=by
    exact sum.trans (mul_le_mul_of_nonneg_left cap (by norm_num))
  have bound:(∑i∈Finset.range k,(R.word t i).fee)≤⌈2*R.C⌉₊:=by exact_mod_cast bd.trans (Nat.le_ceil _)
  have eq: (∑i∈Finset.range k,(R.word t i).fee)=∑i∈Finset.range n,(R.word t i).fee:=by
    apply Finset.sum_subset (Finset.range_mono kn)
    intro i _ ni
    have ki:k≤ i:=Nat.le_of_not_gt (fun lt=>ni (Finset.mem_range.mpr lt))
    rw [R.blank i (late i ki)]
  change (∑i∈Finset.range n,(R.word t i).fee)≤_
  rw [←eq]
  omega

lemma slots {t:ℕ}(ht:t∈R.dates)(i:ℕ):(R.word t i).slot≤64*(R.word t i).fee:=by
  rcases (starts_le R.key ht i).lt_or_eq with lt|eq
  · rw [R.read i lt.ne]
    exact (slot_band R.mp (R.dose_min lt (R.member ht)) (R.price_one lt (R.member ht))).2.le
  · rw [R.blank i eq];decide

lemma unprice {t:ℕ}(ht:t∈R.dates)(i:ℕ):recoverFee (R.word t i).slot=(R.word t i).fee:=by
  rcases (starts_le R.key ht i).lt_or_eq with lt|eq
  · rw [R.read i lt.ne]
    exact slot_fee R.mp (R.dose_min lt (R.member ht)) (R.price_one lt (R.member ht))
  · rw [R.blank i eq];decide

def K:ℕ:=level R.m (R.total R.T)

lemma levelAt {t:ℕ}(i:ℕ):(R.word t i).level=level R.m (R.dose (R.anchor t i) t):=by
  by_cases eq:R.anchor t i=t
  · rw [R.blank i eq,eq];simp [dose,level]
  · rw [R.read i eq];rfl

lemma levels {t:ℕ}(ht:t∈R.dates):Antitone (fun i=>(R.word t i).level):=by
  intro i j ij
  change (R.word t j).level≤(R.word t i).level
  rw [R.levelAt,R.levelAt];apply level_mono R.mp
  exact sub_le_sub_left (R.mono ((starts_mono R.key ht) ij)) _

lemma top {t:ℕ}(ht:t∈R.dates):(R.word t 0).level≤R.K:=by
  rw [R.levelAt];apply level_mono R.mp
  have time:=R.mono (R.member ht)
  have nn:0≤R.total (R.anchor t 0):=R.nonneg _
  dsimp only [dose];linarith only [nn,time]

def prior (t:ℕ):ℕ→ℕ
  | 0=>R.K
  | i+1=>(R.word t i).level

def gap (t i:ℕ):ℕ:=R.prior t i-(R.word t i).level

lemma le_prior {t:ℕ}(ht:t∈R.dates)(i:ℕ):(R.word t i).level≤R.prior t i:=by
  cases i with
  | zero=>exact R.top ht
  | succ i=>exact R.levels ht (Nat.le_succ i)

lemma gaps {t:ℕ}(ht:t∈R.dates)(k:ℕ):
    (∑i∈Finset.range k,R.gap t i)+R.prior t k=R.K:=by
  induction k with
  | zero=>simp [prior]
  | succ k ih=>
    rw [Finset.sum_range_succ,Nat.add_assoc]
    change _+(R.prior t k-(R.word t k).level+(R.word t k).level)=_
    rw [Nat.sub_add_cancel (R.le_prior ht k)];exact ih
lemma decode {t:ℕ}(ht:t∈R.dates)(i:ℕ): record R.key R.dates t i=
    if (R.word t i).fee=0 then none else some (R.word t i):=by
  rcases (starts_le R.key ht i).lt_or_eq with lt|eq
  · rw [R.read i lt.ne]
    have fp:0<((feeOf (R.price (R.anchor t i) t)):ℝ):=(zero_lt_one.trans_le (R.price_one lt (R.member ht))).trans_le (roundFee (R.price_one lt (R.member ht))).1
    have pos:(R.key (R.anchor t i) t).fee≠0:=Nat.ne_of_gt (by exact_mod_cast fp)
    rw [ite_eq_right pos]
    change (if t=R.anchor t i then _ else _)=_
    rw [ite_eq_right (show t≠R.anchor t i from lt.ne')]
    rfl
  · rw [R.blank i eq,ite_eq_left (show (⟨0,0,0⟩:Label).fee=0 from rfl)]
    change (if t=R.anchor t i then _ else _)=_
    rw [ite_eq_left (show t=R.anchor t i from eq.symm)]

lemma cost {t v:ℕ}(ht:t∈R.dates)(hv:v∈R.dates){n:ℕ}
    (sameGap:∀i<n,R.gap t i=R.gap v i)
    (sameFee:∀i<n,(R.word t i).fee=(R.word v i).fee)
    (sameSlot:∀i<n,(R.word t i).slot=(R.word v i).slot):
    ∀i<n,record R.key R.dates t i=record R.key R.dates v i:=by
  have levels(i:ℕ)(lim:i<n):(R.word t i).level=(R.word v i).level:=by
    induction i with
    | zero=>
      have a:=sameGap 0 lim;have b:=R.le_prior ht 0;have c:=R.le_prior hv 0
      dsimp only [gap,prior] at a b c;omega
    | succ i ih=>
      have a:=sameGap (i+1) lim;have b:=R.le_prior ht (i+1);have c:=R.le_prior hv (i+1)
      have d:=ih (by omega)
      dsimp only [gap,prior] at a b c;omega
  intro i hi
  have eq:R.word t i=R.word v i:=by
    have l:=levels i hi;have f:=sameFee i hi;have s:=sameSlot i hi
    revert l f s
    generalize R.word t i=a;generalize R.word v i=b
    cases a;cases b;simp;tauto
  rw [R.decode ht,R.decode hv,eq]

lemma horizon :
    let n:=R.n
    R.dates.card≤(n+R.K).choose n*(n+64*⌈2*R.C⌉₊).choose n:=by
  intro n
  let f:=fun (t:R.dates)(i:Fin n)=>R.gap t i
  let h:=fun (t:R.dates)=>(fun i:Fin n=>(R.word t i).slot)
  let J:=64*⌈2*R.C⌉₊
  have fc(t:R.dates):(∑i,f t i)≤R.K:=by
    dsimp only [f];rw [Fin.sum_univ_eq_sum_range];have:=R.gaps t.property n;omega
  have hc(t:R.dates):(∑i,h t i)≤J:=by
    dsimp only [h];rw [Fin.sum_univ_eq_sum_range (fun i=>(R.word t i).slot) n]
    have ss:=Finset.sum_le_sum (s:=Finset.range n) (fun i _=>R.slots t.property i)
    rw [←Finset.mul_sum] at ss
    exact ss.trans (Nat.mul_le_mul_left 64 (R.fees t.property))
  have inj(t v:R.dates)(e:f t=f v)(d:h t=h v):t=v:=by
    apply Subtype.ext
    apply same_date R.key (R.done t.property) (R.done v.property)
    apply R.cost t.property v.property
    · intro i hi;exact congrFun e (⟨i,hi⟩:Fin n)
    · intro i hi;rw [←R.unprice t.property,←R.unprice v.property];exact congrArg recoverFee (congrFun d (⟨i,hi⟩:Fin n))
    · intro i hi;exact congrFun d (⟨i,hi⟩:Fin n)
  simpa [J,two_mul] using twoWords f h R.K J fc hc inj
end DateCount
end
end LongTails.Proofs.SeparableLogisticIntervals
