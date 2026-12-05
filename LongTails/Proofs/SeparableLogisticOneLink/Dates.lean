import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticOneLink.Burn
import LongTails.Proofs.SeparableLogisticNestedPair.FiveCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkClock

def stride (J:ℕ):=2*J+1
def width (P J:ℕ):=P*stride J+4
def former (P:ℕ):=2*P+3
def boundary (J i:ℕ):=(i+1)*stride J
def slot (P J t:ℕ):=if t<2*P then boundary J (t/2) - (if t%2=0 then 1 else 0) else P*stride J+1+(t-2*P)
def lift (P J start t:ℕ):=if t<start then t else
  start+((t-start)/former P)*width P J+slot P J ((t-start)%former P)

lemma regular (J:ℕ) (i:Fin P) :
    slot P J (2*i.val)=boundary J i.val-1 ∧ slot P J (2*i.val+1)=boundary J i.val := by
  have h:=i.isLt
  simp only [slot,show 2*i.val<2*P by omega,show 2*i.val+1<2*P by omega,ite_true]
  rw [show 2*i.val/2=i.val by omega,show (2*i.val+1)/2=i.val by omega,
      show 2*i.val%2=0 by omega,show (2*i.val+1)%2=1 by omega]
  simp

lemma tail (P J k:ℕ):slot P J (2*P+k)=P*stride J+1+k:=by simp [slot]

lemma bounds (P J:ℕ) (t:ℕ) (ht:t<former P) : slot P J t<width P J:=by
  unfold slot
  split
  · rename_i a
    have sharp:t/2+1≤P:=by omega
    have :=Nat.mul_le_mul_right (stride J) sharp
    dsimp [width,boundary];omega
  · dsimp [width,former] at *;omega

lemma slots (J:ℕ) (jp:0<J) (t:ℕ) (_ht:t+1<former P) :slot P J t<slot P J (t+1):=by
  have st:2≤stride J:=by dsimp [stride];omega
  by_cases h:t<2*P
  · let i:Fin P:=⟨t/2,by omega⟩
    rcases Nat.mod_two_eq_zero_or_one t with m|m
    · have e:t=2*i.val:=by dsimp [i];omega
      conv_lhs => rw [e,(regular J i).1]
      conv_rhs => rw [e,(regular J i).2]
      have b:1≤boundary J i:=by unfold boundary;rw [Nat.add_mul,Nat.one_mul];omega
      omega
    · have e:t=2*i.val+1:=by dsimp [i];omega
      conv_lhs => rw [e,(regular J i).2]
      by_cases last:i.val+1<P
      · let j:Fin P:=⟨i.val+1,last⟩
        have eq:t+1=2*j.val:=by dsimp [j];omega
        rw [eq,(regular J j).1]
        dsimp only [j,boundary];simp only [Nat.add_mul,Nat.one_mul];omega
      · have final:i.val+1=P:=by have := i.isLt;omega
        have eq:t+1=2*P+0:=by omega
        rw [eq,tail]
        change (i.val+1)*stride J<_;rw [final];omega
  · have e:t=2*P+(t-2*P):=by omega
    conv_lhs=>rw [e,tail]
    have f:t+1=2*P+(t+1-2*P):=by omega
    rw [f,tail];omega

lemma local_strict (jp:0<J) (x y:Fin (former P)) (h:x.val<y.val): slot P J x<slot P J y:=by
  have m:StrictMono (fun x:Fin (former P)=>slot P J x):=by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact slots J jp i.val i.succ.isLt
  exact m h

lemma dense (P J s k t:ℕ) (tt:t<former P):
    lift P J s (s+k*former P+t)=s+k*width P J+slot P J t:=by
  have op:0<former P:=by dsimp [former];omega
  have g : ¬ s+k*former P+t<s:=by omega
  rw [lift,ite_eq_right g,show s+k*former P+t-s=t+k*former P by omega]
  rw [Nat.add_mul_div_right _ _ op,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt tt,Nat.div_eq_of_lt tt]
  simp

lemma strict (P J start:ℕ) (jp:0<J):StrictMono (lift P J start) :=by
  intro t u tu
  by_cases entered:t<start
  · rw [lift,ite_eq_left entered]
    by_cases late:u<start
    · rw [lift,ite_eq_left late];exact tu
    · rw [lift,ite_eq_right late];omega
  have eu:¬u<start:=by omega
  rw [lift,ite_eq_right entered,lift,ite_eq_right eu]
  let A:=former P
  have ap:0<A:=by dsimp [A,former];omega
  have dx:=Nat.div_add_mod' (t-start) A
  have dy:=Nat.div_add_mod' (u-start) A
  have b1:=Nat.mod_lt (t-start) ap
  have b2:=Nat.mod_lt (u-start) ap
  have ord:(t-start)/A≤(u-start)/A:=Nat.div_le_div_right (by omega)
  by_cases e:(t-start)/A=(u-start)/A
  · have l:(t-start)%A<(u-start)%A:=by rw [e] at dx;omega
    have m:=local_strict jp (⟨_,b1⟩:Fin A) ⟨_,b2⟩ l
    change start+((t-start)/A)*width P J+slot P J ((t-start)%A) < start+((u-start)/A)*width P J+slot P J ((u-start)%A)
    rw [e];dsimp only at m;omega
  · have z:(t-start)/A+1≤(u-start)/A:=by omega
    have mul:=Nat.mul_le_mul_right (width P J) z
    rw [Nat.add_mul,Nat.one_mul] at mul
    have cap:=bounds P J _ b1
    change start+((t-start)/A)*width P J+slot P J ((t-start)%A) < start+((u-start)/A)*width P J+slot P J ((u-start)%A)
    omega

def before (f:ℕ→ℕ) (T t:ℕ):= ((Finset.range T).filter (fun i=>f i<t)).card

lemma compressed (f:ℕ→ℕ) (inj:StrictMono f) (T t:ℕ) (h:t≤T):
    before f T (f t)=t := by
  have eq:(Finset.range T).filter (fun i=>f i<f t)=Finset.range t:=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,inj.lt_iff_lt]
    omega
  simp only [before,eq,Finset.card_range]
lemma counts {E:Type*} [AddCommMonoid E] (f:ℕ→ℕ) (inj:StrictMono f) (T t:ℕ) (a:ℕ→E):
    ∑i∈(Finset.range T).filter (fun i=>f i<t), a i=∑i∈Finset.range (before f T t),a i:=by
  classical
  let I:=(Finset.range T).filter (fun i=>f i<t)
  have lower {i j:ℕ} (hi:i≤j) (m:j∈I) : i∈I:=by
    rcases Finset.mem_filter.mp m with ⟨tt,fj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.trans_lt (Finset.mem_range.mp tt)),(inj.monotone hi).trans_lt fj⟩
  have eq:I=Finset.range I.card:=by
    apply Finset.eq_of_subset_of_card_le (t:=Finset.range I.card)
    · intro i hi
      apply Finset.mem_range.mpr
      have sub:Finset.range (i+1)⊆I:=by intro j hj;exact lower (by have :=Finset.mem_range.mp hj;omega) hi
      have card:=Finset.card_le_card sub
      simpa only [Finset.card_range,Nat.succ_le_iff] using card
    · simp
  change ∑i∈I,a i=∑i∈Finset.range I.card,a i
  nth_rw 1 [eq]

end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkClock

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open SeparableLogisticMixedPivots (Gate)
open OneLinkClock (stride width lift)
open ExpandedClock (rank rankRow)
noncomputable section
variable {K P J:ℕ}

def total (burn K P J:ℕ):=burn+1+K*width P J
def oldEnd (burn K P:ℕ):=SeparableLogisticPivotClock.length burn K P
def atOld (N:ℤ) (burn:ℕ) (j:ℕ):Option (SeparableLogisticPivotClock.Tick K P):=
  let t:=OneLinkClock.before (lift P J (burn+1)) (oldEnd burn K P) j
  if h:t<oldEnd burn K P ∧ lift P J (burn+1) t=j then some (SeparableLogisticPivotClock.tick N burn ⟨t,h.1⟩) else none

def base (burn J:ℕ) (k:Fin K):=burn+1+(K-1-k.val)*width P J
def auxDate (burn:ℕ) (k:Fin K) (i:Fin P) (j:Fin J) (plus:Bool):=
  base (P:=P) burn J k+(P-1-i.val)*stride J+2*(J-1-j.val)+(if plus then 1 else 0)
def coreDate (J burn:ℕ) (k:Fin K) (a:Gate P):=
  lift P J (burn+1) (SeparableLogisticPivotClock.slot burn (k,a)).1.val
def address (burn:ℕ):Pivot K P J→ℕ×Fin 5
  | .core k a=>(coreDate J burn k a,(SeparableLogisticPivotClock.location a).2.castLE (by decide))
  | .joint k plus=>(coreDate J burn k (.third:Gate P),if plus then 3 else 4)
  | .aux k s j plus=>(auxDate burn k (rankRow s) j plus,if plus then 3 else 4)

def auxAt (burn t:ℕ):Option (Fin K×Fin P×Fin J×Bool):=
  let x:=t-(burn+1)
  let s:=x%width P J
  let j:=s%stride J
  if h:burn<t ∧ x/width P J<K ∧ s/stride J<P ∧ j/2<J then
    some (⟨K-1-x/width P J,by exact (Nat.sub_le ..).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.2.1) (by decide))⟩,⟨P-1-s/stride J,by exact (Nat.sub_le ..).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.2.2.1) (by decide))⟩,⟨J-1-j/2,by omega⟩,decide (j%2=1))
  else none

def label (N m:ℤ) (burn t:ℕ) (i:Fin 5):Mark K P J:=
  let old:=atOld (J:=J) (K:=K) (P:=P) N burn t
  if h:i.val<3 then match old with
    | some o=>Mark.ofCore (SeparableLogisticPivotActions.read N o ⟨i.val,h⟩)
    | none=>.sat false
  else match auxAt (K:=K) (P:=P) (J:=J) burn t with
    | some (k,s,j,plus)=>if (plus && i.val==3)||(!plus && i.val==4)
      then .gate (.aux k (rank s true) j plus) else .sat false
    | none=>match old with
      | some .start=>.half
      | some (.burn x)=>.sat (decide (OneLinkBurn.residue N m (OneLinkBurn.counter N m (t-1)) x<0))
      | some (.third k)=>.gate (.joint k (decide (i.val=3)))
      | _=>.sat false

lemma atOld_lift {N:ℤ} (burn J:ℕ) (jp:0<J) (u:Fin (oldEnd burn K P)):
    atOld (J:=J) N burn (lift P J (burn+1) u.val)=some (SeparableLogisticPivotClock.tick N burn u) :=by
  simp only [atOld,OneLinkClock.compressed _ (OneLinkClock.strict P J (burn+1) jp) _ _ u.isLt.le,
    u.isLt,true_and,eq_self,dite_true]
  rfl

lemma coreDate_eq (J burn:ℕ) (k:Fin K) (g:Gate P):coreDate J burn k g=
    base (P:=P) burn J k+OneLinkClock.slot P J (SeparableLogisticPivotClock.location g).1:=
  OneLinkClock.dense P J _ _ _ (SeparableLogisticPivotClock.location_lt g)

lemma base_lt {burn J:ℕ} (k:Fin K) (i:ℕ) (h:i<width P J):
    base (P:=P) burn J k+i<total burn K P J:=by
  have g:=Nat.mul_le_mul_right (width P J) (show K-1-k.val+1≤K by omega)
  rw [Nat.add_mul,Nat.one_mul] at g
  dsimp [base,total];omega

lemma auxBound (burn:ℕ) (k:Fin K) (i:Fin P) (j:Fin J) (plus:Bool):
    auxDate burn k i j plus<total burn K P J:=by
  have c:=Nat.mul_le_mul_right (stride J) (show P-1-i.val+1≤P by omega)
  rw [Nat.add_mul,Nat.one_mul] at c
  rw [auxDate]
  have h:2*(J-1-j.val)+(if plus then 1 else 0)<stride J:=by dsimp [stride];split <;> omega
  simp only [Nat.add_assoc]
  apply base_lt
  dsimp only [width];omega

lemma address_bound (burn:ℕ) (p:Pivot K P J):(address burn p).1<total burn K P J:=by
  cases p with
  | aux k s j plus=>exact auxBound burn k _ j plus
  | core k a=>
    change coreDate J burn k a<_
    rw [coreDate_eq];apply base_lt
    exact OneLinkClock.bounds P J _ (SeparableLogisticPivotClock.location_lt a)
  | joint k plus=>
    change coreDate J burn k (.third:Gate P)<_
    rw [coreDate_eq];apply base_lt
    exact OneLinkClock.bounds P J _ (SeparableLogisticPivotClock.location_lt (.third:Gate P))

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open OneLinkClock (stride width)
open SeparableLogisticMixedPivots (Gate)
open ExpandedClock (rank rankRow)
variable {K P J:ℕ}
noncomputable section

def cell (k:Fin K) (i:Fin P) (burn J:ℕ):=base (P:=P) burn J k+(P-1-i.val)*stride J
def bit (j:Fin J) (plus:Bool):=2*(J-1-j.val)+(if plus then 1 else 0)

lemma within (i:Fin P) {s:ℕ} (h:s<stride J): (P-1-i.val)*stride J+s<width P J:=by
  have u:=Nat.mul_le_mul_right (stride J) (show P-1-i.val+1≤P by omega)
  rw [Nat.add_mul,Nat.one_mul] at u
  dsimp only [width];omega

lemma decomp (burn:ℕ) (k:Fin K) {x:ℕ} (lt:x<width P J):
    let t:=base (P:=P) burn J k+x
    burn<t ∧ (t-(burn+1))/width P J=K-1-k.val ∧ (t-(burn+1))%width P J=x:=by
  intro t
  have e:t-(burn+1)=x+(K-1-k.val)*width P J:=by dsimp [t,base];omega
  have wp:0<width P J:=by dsimp [width];omega
  rw [e,Nat.add_mul_div_right _ _ wp,Nat.div_eq_of_lt lt,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  exact ⟨by dsimp [t,base];omega,rfl,rfl⟩

lemma decode (burn:ℕ) (k:Fin K) (i:Fin P) (s:ℕ) (h:s<stride J):
    auxAt (K:=K) (P:=P) (J:=J) burn (cell k i burn J+s)=
      if hh:s/2<J then some (k,i,⟨J-1-s/2,by have :=Nat.sub_le (J-1) (s/2);omega⟩,decide (s%2=1)) else none:=by
  let x:=(P-1-i.val)*stride J+s
  have z:=decomp burn k (within i h)
  have pos:0<stride J:=by dsimp [stride];omega
  have d:x/stride J=P-1-i.val:=by dsimp only [x];rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add]
  have r:x%stride J=s:=by dsimp only [x];rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  have ka:K-1-k.val<K:=by omega
  have ia:P-1-i.val<P:=by omega
  have eq:cell k i burn J+s=base (P:=P) burn J k+x:=by dsimp only [cell,x];omega
  let t:=cell k i burn J+s
  have a:burn<t:=by dsimp only [t];rw [eq];exact z.1
  have b:(t-(burn+1))/width P J=K-1-k.val:=by dsimp only [t];rw [eq];exact z.2.1
  have rem:(t-(burn+1))%width P J=x:=by dsimp only [t];rw [eq];exact z.2.2
  have hr:(t-(burn+1))%width P J%stride J=s:=rem ▸ r
  have hd:(t-(burn+1))%width P J/stride J=P-1-i.val:=rem ▸ d
  change auxAt burn t=_
  by_cases bound:s/2<J
  · have ok:burn<t ∧ (t-(burn+1))/width P J<K ∧ (t-(burn+1))%width P J/stride J<P ∧ (t-(burn+1))%width P J%stride J/2<J:=
      ⟨a,b.symm ▸ ka,hd.symm ▸ ia,hr.symm ▸ bound⟩
    rw [auxAt,dite_eq_left ok,dite_eq_left bound]
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq]
    refine ⟨Fin.ext ?_,Fin.ext ?_,?_,?_⟩
    · dsimp;omega
    · dsimp;omega
    · rw [hr]
    · rw [hr]
  · have no:¬(burn<t ∧ (t-(burn+1))/width P J<K ∧ (t-(burn+1))%width P J/stride J<P ∧ (t-(burn+1))%width P J%stride J/2<J):=by
      intro h'; exact bound (hr ▸ h'.2.2.2)
    rw [auxAt,dite_eq_right no,dite_eq_right bound]

lemma decodeAux (burn:ℕ) (k:Fin K) (i:Fin P) (j:Fin J) (plus:Bool):
    auxAt (K:=K) (P:=P) (J:=J) burn (auxDate burn k i j plus)=some (k,i,j,plus):=by
  have e:auxDate burn k i j plus=cell k i burn J+bit j plus:=by dsimp [auxDate,cell,bit];omega
  have b:bit j plus<stride J:=by dsimp [bit,stride];split <;> omega
  rw [e,decode burn k i _ b]
  have a:(bit j plus)/2=J-1-j.val:=by dsimp [bit];split <;> omega
  have p:decide (bit j plus % 2=1)=plus:=by cases plus <;> simp [bit,Nat.mul_comm 2]
  simp only [a,p,dite_eq_left (show J-1-j.val<J by omega)]
  simp only [Option.some.injEq,Prod.mk.injEq,true_and,and_true,eq_self]
  apply Fin.ext;dsimp;omega

lemma noneTail (burn:ℕ) (k:Fin K) (d:ℕ) (small:d<4):
    auxAt (K:=K) (P:=P) (J:=J) burn (base (P:=P) burn J k+(P*stride J+d))=none:=by
  let x:=P*stride J+d
  have lt:x<width P J:=by dsimp [x,width];omega
  have z:=decomp burn k lt
  have pos:0<stride J:=by dsimp [stride];omega
  have u:P≤x/stride J:=(Nat.le_div_iff_mul_le pos).mpr (by dsimp [x];omega)
  let t:=base (P:=P) burn J k+x
  have zr:(t-(burn+1))%width P J=x:=z.2.2
  have no:¬(burn<t ∧ (t-(burn+1))/width P J<K ∧ (t-(burn+1))%width P J/stride J<P ∧ (t-(burn+1))%width P J%stride J/2<J):=by
    intro h; exact (not_lt.mpr u) (zr ▸ h.2.2.1)
  change auxAt burn t=none
  rw [auxAt,dite_eq_right no]

lemma noneBurn {burn t:ℕ} (h:t≤burn):auxAt (K:=K) (P:=P) (J:=J) burn t=none:=by simp [auxAt,not_lt.mpr h]

lemma oldCore (N:ℤ) (jp:0<J) (burn:ℕ) (k:Fin K) (a:Gate P):
    atOld (K:=K) (P:=P) (J:=J) N burn (coreDate J burn k a)=some (ExpandedClock.gateTick k a):=by
  have atdate:=atOld_lift (N:=N) (K:=K) (P:=P) burn J jp (SeparableLogisticPivotClock.slot burn (k,a)).1
  rw [coreDate,atdate]
  have bl:=SeparableLogisticPivotClock.block N k (SeparableLogisticPivotClock.location a).1 (SeparableLogisticPivotClock.location_lt a) (b:=burn)
  change SeparableLogisticPivotClock.tick N burn (SeparableLogisticPivotClock.slot burn (k,a)).1=_ at bl
  rw [bl]
  cases a with
  | initial=>rw [show (SeparableLogisticPivotClock.location (Gate.initial:Gate P)).1=2*P from rfl,SeparableLogisticPivotClock.initial_at];rfl
  | third=>rw [show (SeparableLogisticPivotClock.location (Gate.third:Gate P)).1=2*P+1 from rfl,SeparableLogisticPivotClock.third_at];rfl
  | pair i fst=>rw [SeparableLogisticPivotClock.pair_at];rfl

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open OneLinkClock (lift width stride before)
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticPivotClock (offset)
variable {K P J:ℕ}
noncomputable section

def leftTick (burn:ℕ) (k:Fin K) (i:Fin P):=offset burn P k+2*(P-1-i.val)
lemma dates (burn:ℕ) (k:Fin K) (i:Fin P):
    coreDate J burn k (.pair i true)=cell k i burn J+2*J ∧
    coreDate J burn k (.pair i false)=cell k i burn J+stride J:=by
  let d:Fin P:=⟨P-1-i.val,by omega⟩
  have h:=OneLinkClock.regular (P:=P) J d
  rw [coreDate_eq,coreDate_eq]
  change _+OneLinkClock.slot P J (2*d.val+0)=_ ∧ _+OneLinkClock.slot P J (2*d.val+1)=_
  rw [Nat.add_zero,h.1,h.2]
  dsimp only [OneLinkClock.boundary,cell,d];rw [Nat.add_mul,Nat.one_mul]
  dsimp only [stride];omega

lemma leftval (burn:ℕ) (k:Fin K) (i:Fin P):
    lift P J (burn+1) (leftTick burn k i)=cell k i burn J+2*J:=(dates burn k i).1
lemma rightval (burn:ℕ) (k:Fin K) (i:Fin P):
    lift P J (burn+1) (leftTick burn k i+1)=cell k i burn J+stride J:=by
  have h:=(dates (J:=J) burn k i).2
  change lift P J (burn+1) (_+(2*(P-1-i.val)+1))=_ at h
  simpa only [leftTick,Nat.add_assoc] using h

lemma leftBound (burn:ℕ) (k:Fin K) (i:Fin P):leftTick burn k i<oldEnd burn K P:=
  (SeparableLogisticPivotClock.slot burn (k,Gate.pair i true)).1.isLt

lemma prev_inside (burn:ℕ) (k:Fin K) (i:Fin P) (inside:i.val+1<P):
    let a:Fin P:=⟨i.val+1,inside⟩
    leftTick burn k a+1=leftTick burn k i-1 ∧
    lift P J (burn+1) (leftTick burn k i-1)=cell k i burn J:=by
  intro a
  have e:P-1-i.val=(P-1-a.val)+1:=by dsimp only [a];omega
  have f:leftTick burn k a+1=leftTick burn k i-1:=by dsimp only [leftTick];rw [e];omega
  rw [←f,rightval]
  dsimp only [cell];rw [e,Nat.add_mul,Nat.one_mul];omega

lemma prev_first (burn:ℕ) (k:Fin K) (i:Fin P) (top:i.val+1=P):
    lift P J (burn+1) (leftTick burn k i-1)+1=cell k i burn J:=by
  have d:P-1-i.val=0:=by omega
  simp only [cell,leftTick,d,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,offset,base]
  let q:=K-1-k.val
  by_cases z:q=0
  · change lift P J (burn+1) (burn+1+q*_ -1)+1=burn+1+q*_
    simp [z,lift]
  · have qf:q=q-1+1:=by omega
    let F:=OneLinkClock.former P
    have fp:0<F:=by dsimp [F,OneLinkClock.former];omega
    have fe:SeparableLogisticPivotClock.width P=F:=rfl
    change lift P J (burn+1) (burn+1+q*SeparableLogisticPivotClock.width P-1)+1=burn+1+q*width P J
    rw [fe]
    have addr:(burn+1+q*F-1)=burn+1+(q-1)*F+(F-1):=by
      conv_lhs=>rw [qf,Nat.add_mul,Nat.one_mul]
      omega
    rw [addr,OneLinkClock.dense P J _ _ _ (show F-1<F by omega)]
    have last:F-1=2*P+2:=by dsimp [F,OneLinkClock.former]
    rw [last,OneLinkClock.tail]
    conv_rhs=>rw [qf,Nat.add_mul,Nat.one_mul]
    dsimp only [width];omega

lemma before_gap (f:ℕ→ℕ) (mono:StrictMono f) {T u t:ℕ} (ul:u<T) (pos:0<u) (pre:f (u-1)<t) (next:t≤f u):
    before f T t=u:=by
  have sg:∀i,i<T→ (f i<t ↔ i<u):=by
    intro i _;constructor
    · intro h;by_contra! no;exact (not_lt.mpr (next.trans (mono.monotone no))) h
    · intro h;exact (mono.monotone (show i≤u-1 by omega)).trans_lt pre
  have eq:(Finset.range T).filter (fun i=>f i<t)=Finset.range u:=by
    ext i;by_cases h:i<T
    · simp [h,sg i h]
    · simp [h,show ¬i<u by omega]
  simp [before,eq]

lemma old_gap (N:ℤ) {burn u t:ℕ} (jp:0<J) (ul:u<oldEnd burn K P) (pos:0<u)
    (prev:lift P J (burn+1) (u-1)<t) (next:t<lift P J (burn+1) u):
    atOld (K:=K) (P:=P) (J:=J) N burn t=none:=by
  let f:=lift P J (burn+1)
  have n:=before_gap f (OneLinkClock.strict P J (burn+1) jp) ul pos prev next.le
  have no:¬ (u<oldEnd burn K P ∧ lift P J (burn+1) u=t):=by omega
  change before (lift P J (burn+1)) (oldEnd burn K P) t=u at n
  simp only [atOld,n,dite_eq_right no]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
