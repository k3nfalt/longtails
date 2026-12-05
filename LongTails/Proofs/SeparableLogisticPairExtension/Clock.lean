import LongTails.Proofs.SeparableLogisticPairExtension.Dates
import LongTails.Proofs.SeparableLogisticNestedPair.CalendarSize

namespace LongTails.Proofs.SeparableLogisticPairExtension.Clock

open SeparableLogisticNestedPair.ExpandedClock
noncomputable section

def start (b P J L h : ℕ) := Dates.time b P J h+h*(2*L)
def horizon (b K P J L : ℕ) := start b P J L (Dates.count K P J)

lemma increment (b P J L h : ℕ) (jp : 0<J) (pp : 0<P) :
    start b P J L h+2*L+1≤start b P J L (h+1) ∧
    start b P J L (h+1)≤start b P J L h+2*L+5 := by
  have gap:=Dates.gap b P J h jp pp
  unfold start
  rw [Nat.add_mul,Nat.one_mul]
  omega

lemma ordered (b P J L : ℕ) (jp : 0<J) (pp : 0<P) :
    StrictMono (start b P J L) := strictMono_nat_of_lt_succ fun h=>by
  have w:=(increment b P J L h jp pp).1;omega

def block (b P J L C t : ℕ) := Nat.findGreatest (fun h=>start b P J L h≤t) (C-1)

lemma whereBlock (b P J L C t : ℕ) (first : b+1≤t)
    (ended : t<start b P J L C) :
    let h:=block b P J L C t
    h<C ∧ start b P J L h≤t ∧ t<start b P J L (h+1) := by
  intro h
  have zero : start b P J L 0≤t := by simpa [start,Dates.origin] using first
  have ne : C≠0:=by rintro rfl;omega
  have bound : h≤C-1:=Nat.findGreatest_le _
  have lt : h<C:=by omega
  have mem : start b P J L h≤t:=Nat.findGreatest_spec (P:=fun i=>start b P J L i≤t) (Nat.zero_le (C-1)) zero
  refine ⟨lt,mem,?_⟩
  by_contra! counter
  by_cases last : h+1=C
  · rw [last] at counter;omega
  · have up : h+1≤C-1:=by omega
    have large : h+1≤h:=Nat.le_findGreatest up counter
    omega

lemma blockAt (b P J L C t h : ℕ) (jp : 0<J) (pp : 0<P) (lt : h<C)
    (lo : start b P J L h≤t) (hi : t<start b P J L (h+1)) :
    block b P J L C t=h := by
  have mono:=ordered b P J L jp pp
  have base:=mono.monotone (Nat.zero_le h)
  have zero : start b P J L 0=b+1:=by simp [start,Dates.origin]
  have w:=whereBlock b P J L C t (by omega) (hi.trans_le (mono.monotone lt))
  by_contra neq
  rcases lt_or_gt_of_ne neq with small|large
  · have hh:=mono.monotone (show block b P J L C t+1≤h by omega)
    omega
  · have hh:=mono.monotone (show h+1≤block b P J L C t by omega)
    omega

inductive Phase where
  | old (date : ℕ)
  | pair (h i : ℕ) (plus : Bool)
deriving DecidableEq

def phase (b P J L C t : ℕ) : Phase :=
  if t<b+1 then .old t else
    let h:=block b P J L C t
    let e:=t-start b P J L h
    if e<2*L then .pair h (L-1-e/2) (decide (e%2=1))
    else .old (Dates.time b P J h+(e-2*L))

lemma pairAt (b P J L C h i : ℕ) (jp : 0<J) (pp : 0<P) (hc : h<C) (ii : i<L)
    (side : Bool) :
    let d:=2*(L-1-i)+(if side then 1 else 0)
    phase b P J L C (start b P J L h+d)=.pair h i side := by
  intro d
  have dl : d<2*L:=by dsimp only [d];split <;> omega
  have t0:= (increment b P J L h jp pp).1
  have b0 : b+1≤start b P J L h:=by simpa only [start,Dates.origin,Nat.zero_mul,Nat.add_zero] using (ordered b P J L jp pp).monotone (Nat.zero_le h)
  have named:=blockAt b P J L C (start b P J L h+d) h jp pp hc (by omega) (by omega)
  simp only [phase,ite_eq_right (by omega : ¬start b P J L h+d<b+1),named,Nat.add_sub_cancel_left,ite_eq_left dl]
  dsimp only [d];cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> congr 1 <;>
    first | omega | (apply decide_eq_false;omega) | (apply decide_eq_true;omega)

lemma oldAt (b P J L C h i : ℕ) (jp : 0<J) (pp : 0<P) (hc : h<C)
    (inBlock : Dates.time b P J h+i<Dates.time b P J (h+1)) :
    let t:= start b P J L h+2*L+i
    phase b P J L C t=.old (Dates.time b P J h+i) := by
  intro t
  have hi : t<start b P J L (h+1):=by dsimp [t,start];rw [Nat.add_mul,Nat.one_mul];omega
  have lo : start b P J L h≤t:=by dsimp [t];omega
  have b0 : b+1≤start b P J L h:=by simpa only [start,Dates.origin,Nat.zero_mul,Nat.add_zero] using (ordered b P J L jp pp).monotone (Nat.zero_le h)
  rw [phase,ite_eq_right (by omega),blockAt b P J L C t h jp pp hc lo hi]
  have e : t-start b P J L h=2*L+i:=by dsimp only [t];omega
  simp [e]

def oldBlock (b P J C j : ℕ) := block b P J 0 C j

def oldDate (b P J L C j : ℕ) :=
  if j<b+1 then j else j+(oldBlock b P J C j+1)*(2*L)

def pairDate (b P J L h j : ℕ) (side : Bool) :=
  start b P J L h+2*(L-1-j)+(if side then 1 else 0)

lemma oldBounds (b P J C j : ℕ) (lo : b+1≤j) (hi : j<Dates.time b P J C) :
    let h:=oldBlock b P J C j
    h<C ∧ Dates.time b P J h≤j ∧ j<Dates.time b P J (h+1) := by
  simpa only [oldBlock,start,mul_zero,Nat.add_zero,Nat.zero_mul] using whereBlock b P J 0 C j lo
    (by simpa only [start,mul_zero,Nat.add_zero,Nat.zero_mul] using hi)

lemma namedOld (b P J L C j : ℕ) (pp : 0<P) (jp : 0<J) (hi : j<Dates.time b P J C) :
    let t:=oldDate b P J L C j
    t<start b P J L C ∧ phase b P J L C t=.old j := by
  intro t
  by_cases early:j<b+1
  · have z: t=j:=by simp only [t,oldDate,ite_eq_left early]
    have first:= (ordered b P J L jp pp).monotone (Nat.zero_le C)
    rw [show start b P J L 0=b+1 by simp [start,Dates.origin]] at first
    rw [z];exact ⟨early.trans_le first,by simp [phase,early]⟩
  have ne:=Nat.le_of_not_lt early
  let h:=oldBlock b P J C j
  obtain ⟨hc,lo,up⟩:=oldBounds b P J C j ne hi
  change h<C at hc
  change Dates.time b P J h≤j at lo
  change j<Dates.time b P J (h+1) at up
  let d:= j-Dates.time b P J h
  have date:Dates.time b P J h+d=j:=Nat.add_sub_of_le lo
  have a:t=start b P J L h+2*L+d:=by
    simp only [t,oldDate,ite_eq_right early]
    change j+(h+1)*(2*L)=_
    rw [start,Nat.add_mul,Nat.one_mul];omega
  have step:t<start b P J L (h+1):=by
    rw [a];dsimp only [start];rw [Nat.add_mul,Nat.one_mul];omega
  refine ⟨step.trans_le ((ordered b P J L jp pp).monotone hc),?_⟩
  rw [a,oldAt b P J L C h d jp pp hc (date.trans_lt up),date]

lemma namedPair (b P J L C h j : ℕ) (pp : 0<P) (jp : 0<J) (hc : h<C) (jc : j<L) (side : Bool) :
    let t:=pairDate b P J L h j side
    t<start b P J L C ∧ phase b P J L C t=.pair h j side := by
  intro t
  have a: t=start b P J L h+(2*(L-1-j)+(if side then 1 else 0)):=by dsimp [t,pairDate];omega
  have d:2*(L-1-j)+(if side then 1 else 0)<2*L:=by cases side <;> simp <;> omega
  have step: t<start b P J L (h+1):=by have z:=(increment b P J L h jp pp).1;omega
  exact ⟨step.trans_le ((ordered b P J L jp pp).monotone hc),a ▸ pairAt b P J L C h j jp pp hc jc side⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Clock

namespace LongTails.Proofs.SeparableLogisticPairExtension.Clock

lemma address (b P J L C t : ℕ) (jp : 0<J) (pp : 0<P) (live:t<start b P J L C) :
    match phase b P J L C t with
    | .old j=>j<Dates.time b P J C ∧ oldDate b P J L C j=t
    | .pair h i side=>h<C ∧ i<L ∧ pairDate b P J L h i side=t := by
  by_cases early:t<b+1
  · simp only [phase,ite_eq_left early,oldDate]
    have first: start b P J 0 0≤start b P J 0 C:=(ordered b P J 0 jp pp).monotone (Nat.zero_le C)
    simp only [start,Dates.origin,Nat.mul_zero,Nat.add_zero] at first
    exact ⟨early.trans_le first,trivial⟩
  let h:=block b P J L C t
  let a:=start b P J L h
  let e:=t-a
  obtain ⟨hc,lo,up⟩:=whereBlock b P J L C t (by omega) live
  change h<C at hc
  change a≤t at lo
  change t<start b P J L (h+1) at up
  have date:a+e=t:=Nat.add_sub_of_le lo
  rw [phase,ite_eq_right early]
  by_cases inside:e<2*L
  · simp only [ite_eq_left (show t-start b P J L (block b P J L C t)<2*L from inside)]
    refine ⟨hc,(by change L-1-e/2<L;omega),?_⟩
    change a+2*(L-1-(L-1-e/2))+(if decide (e%2=1) then 1 else 0)=t
    split <;> rename_i h₀ <;> simp at h₀ <;> omega
  · simp only [ite_eq_right (show ¬ t-start b P J L (block b P J L C t)<2*L from inside)]
    let s:=Dates.time b P J h
    let j:=s+(e-2*L)
    have next:start b P J L (h+1)=Dates.time b P J (h+1)+h*(2*L)+2*L:=by
      rw [start,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    have fee:s+h*(2*L)+e=t:=date
    rw [next] at up
    have bound:j<Dates.time b P J (h+1):=by dsimp only [j];omega
    have mono:= (ordered b P J 0 jp pp).monotone hc
    have zero:=(ordered b P J 0 jp pp).monotone (Nat.zero_le h)
    simp only [start,Dates.origin,Nat.mul_zero,Nat.add_zero] at mono zero
    have lo₀:s≤j:=Nat.le_add_right ..
    have located:oldBlock b P J C j=h:=blockAt b P J 0 C j h jp pp hc
      (by simpa [start] using lo₀) (by simpa [start] using bound)
    have lt:¬j<b+1:=by change b+1≤s at zero;omega
    refine ⟨bound.trans_le mono,?_⟩
    change oldDate b P J L C j=t
    rw [oldDate,ite_eq_right lt,located,Nat.add_mul,Nat.one_mul]
    dsimp only [j];omega

end LongTails.Proofs.SeparableLogisticPairExtension.Clock

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section

lemma compactDates (b K P J : ℕ) (pp : 0<P) (jp : 0<J) :
    let C:=Dates.count K P J
    b+1+C≤ExpandedClock.horizon b K P J ∧ ExpandedClock.horizon b K P J≤b+1+5*C := by
  intro C
  have inc (h : ℕ) : b+1+h≤Dates.time b P J h ∧ Dates.time b P J h≤b+1+5*h := by
    induction h with
    | zero=>simp [Dates.origin]
    | succ h ih=>have u:=Dates.gap b P J h jp pp;omega
  rw [←Dates.endDate b K P J pp jp];exact inc C

lemma liftedTime {v c : ℝ} (large : (10:ℝ)^100≤v) (phys : v≤c)
    (D : CalendarSize v v) (burn : (D.burn:ℝ)≤24*(D.N:ℝ)+10) (nv : (D.N:ℝ)≤v)
    (pp : 0<pairs D.δ 16384) :
    let K:=epochs D.δ
    let P:=pairs D.δ 16384
    let J:=sweepLength v
    let L:=sweepLength c
    let C:=Dates.count K P J
    let T:=Clock.horizon D.burn K P J L
    v^3/10^24≤(C:ℝ) ∧ c*v^3/10^24≤(T:ℝ) ∧ (T:ℝ)≤c^6 := by
  intro K P J L C T
  have vp:0<v:=by linarith
  have cp:=vp.trans_le phys
  have ju : 9*v/5≤(J:ℝ):=Nat.le_ceil _
  have j0:0<J:=by exact_mod_cast (by linarith only [ju,vp] : (0:ℝ)<(J:ℝ))
  have ll : 9*c/5≤(L:ℝ):=Nat.le_ceil _
  have lu : (L:ℝ)≤9*c/5+1:=(Nat.ceil_lt_add_one (by positivity : 0≤9*c/5)).le
  let A:=ExpandedClock.horizon D.burn K P J
  have d:=compactDates D.burn K P J pp j0
  have d1 : (D.burn:ℝ)+1+C≤A:=by exact_mod_cast d.1
  have d2 : (A:ℝ)≤D.burn+1+5*(C:ℝ):=by exact_mod_cast d.2
  have hi : (A:ℝ)≤v^4:=D.high
  have low : v^3/10^22<(A:ℝ):=by simpa only [pow_succ, mul_comm] using D.low
  have v2 : (10:ℝ)^100≤v^2:=large.trans (by simpa using pow_le_pow_right₀ (by linarith only [large] : 1≤v) (show 1≤2 by decide))
  have h3:=mul_le_mul_of_nonneg_right v2 vp.le
  have cost : v^3/10^24≤(C:ℝ):=by nlinarith only [low,d2,burn,nv,h3,large]
  have eq : T=A+C*(2*L):=by simp only [T,Clock.horizon,Clock.start,C,Dates.endDate D.burn K P J pp j0,A]
  have re : (T:ℝ)=(A:ℝ)+(C:ℝ)*(2*(L:ℝ)):=by exact_mod_cast eq
  have cc : (C:ℝ)≤A:=by linarith only [d1,Nat.cast_nonneg (α:=ℝ) D.burn]
  have high : (A:ℝ)≤c^4:=hi.trans (pow_le_pow_left₀ vp.le phys 4)
  have cs : (10:ℝ)^100≤c:=large.trans phys
  have c5:=mul_le_mul_of_nonneg_right cs (pow_nonneg cp.le 5)
  have c4:=mul_le_mul_of_nonneg_right cs (pow_nonneg cp.le 4)
  have c0:=Nat.cast_nonneg C (α:=ℝ)
  refine ⟨cost,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right cost cp.le,mul_le_mul_of_nonneg_right ll c0,re,
      Nat.cast_nonneg A (α:=ℝ),mul_nonneg cp.le c0]
  · have prod:=mul_le_mul (cc.trans high) lu (Nat.cast_nonneg L (α:=ℝ)) (pow_nonneg cp.le 4)
    nlinarith only [prod,c4,c5,re,high]

end
end LongTails.Proofs.SeparableLogisticPairExtension
