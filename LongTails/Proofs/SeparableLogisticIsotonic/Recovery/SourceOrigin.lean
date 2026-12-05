import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.NestedEnergy
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.BirthDuration

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif Drawdown
noncomputable section

lemma nextTests (a e:ℕ→ℝ) (pos:∀i,0<a i) (ep:∀i,0<e i)
    {s k l : ℕ} {q D:ℝ} (kp:0<k) (lp:0<l)
    (tests0:tests a e s (k+l) (q-D))
    (upper:∀j<k+l,roll e s j≤height a e s k*roll a s j) :
    tests a e (s+k) l ((q-(roll a s k)^2/roll e s k)-D) := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero lp.ne'
  have f (j) (h:j≤m) : roll e (s+k) j≤height a e s k*roll a (s+k) j := by
    have g:=upper (k+j) (by omega)
    rw [roll_add,roll_add,mul_add] at g
    have eq:height a e s k*roll a s k=roll e s k:=div_mul_cancel₀ _ (roll_pos a pos s kp).ne'
    linarith only [g,eq]
  have h:=(strict_split a e pos ep s k m kp (q-D) (by simpa only [Nat.add_succ] using tests0) f).1
  rwa [show q-D-(roll a s k)^2/roll e s k=(q-(roll a s k)^2/roll e s k)-D by ring] at h

lemma minEnergy (a e:ℕ→ℝ) (low:∀i,1/2≤a i) (unit:∀i,e i=(a i)^2)
    (s n:ℕ) (np:0<n) : 1/4≤roll e s n := by
  have le:e s≤roll e s n:=by
    have := Finset.single_le_sum (f:=fun j=>e (s+j))
      (fun j _=>by rw [unit];exact sq_nonneg _) (Finset.mem_range.mpr np)
    simpa only [roll,Nat.add_zero] using this
  rw [unit] at le;nlinarith only [le,pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) (low s) 2]

lemma actualPath (a e top:ℕ→ℝ) (low:∀i,1/2≤a i) (unit:∀i,e i=(a i)^2)
    {A:ℝ} (big:2^20≤A) {v:Span} {T:Layout a e v} (tree:Exact a e top A T)
    (tests0:tests a e v.s (v.stop-v.s) (v.q-A^440)) (i:ℕ) :
    Traced A (1/4) (T.rawPath A i) (roll e v.s (v.stop-v.s)) := by
  have pos:∀i,0<a i:=fun i=>lt_of_lt_of_le (by norm_num) (low i)
  have ep:∀i,0<e i:=fun i=>unit i ▸ sq_pos_of_pos (pos i)
  induction tree with
  | single s q=>simpa [Layout.rawPath,span,Traced] using minEnergy a e low unit s 1 (by decide)
  | @low s m q h data under=>
    simpa [Layout.rawPath,span,Traced] using minEnergy a e low unit s (m+1) (by omega)
  | @split s k l q kp lp heightMax trueRoom eng L R left right ihL ihR=>
    simp only [span,Nat.add_sub_cancel_left] at tests0
    have ltst:tests a e s k (q-A^440):=fun j hj=>tests0 j (by omega)
    have rtst:=nextTests a e pos ep kp lp tests0 heightMax
    simp only [span,Nat.add_sub_cancel_left] at ihL ihR
    obtain ⟨hl,hr⟩:0≤roll e s k ∧ 0≤roll e (s+k) l:=⟨(roll_pos e ep s kp).le,(roll_pos e ep (s+k) lp).le⟩
    simp only [Layout.rawPath,span,Nat.add_sub_cancel_left,roll_add]
    split
    · exact Trace.widen (ihL ltst) (le_add_of_nonneg_right hr)
    · exact Trace.widen (ihR rtst) (le_add_of_nonneg_left hl)
  | @quiet s m q h data large _ sub _ ih=>
    simp only [span,Nat.add_sub_cancel_left] at tests0 ih ⊢
    have child:=ih (fun j hj=>tests0 j (by omega))
    have pc:=old_room a e s m data.positive tests0 (data.prior m le_rfl)
    have pay:=hardPay big (roll_pos a pos s data.nonempty) (roll_pos e ep s data.nonempty)
      (pos (s+m)) data.positive large ((div_le_iff₀ data.positive).mp pc) data.hard.le (data.prior m le_rfl)
    have endE:roll e s (m+1)=roll e s m+(a (s+m))^2:=by
      unfold roll;rw [Finset.sum_range_succ,unit]
    have z:=Trace.push child (le_refl _) pay
    simpa only [Layout.rawPath,span,Nat.add_sub_cancel_left,endE] using z
  | @choice s m q h cut ideal data large active sub _ save ih=>
    simp only [span,Nat.add_sub_cancel_left] at tests0 ih ⊢
    have child:=ih (fun j hj=>tests0 j (by omega))
    apply Trace.widen child
    unfold roll;rw [Finset.sum_range_succ];exact le_add_of_nonneg_right (ep _).le

lemma actualKeep (a e top:ℕ→ℝ) (low:∀i,1/2≤a i) (unit:∀i,e i=(a i)^2)
    {A:ℝ} (big:2^20≤A) {v:Span} {T:Layout a e v} (tree:Exact a e top A T)
    (tests0:tests a e v.s (v.stop-v.s) (v.q-A^440)) (i:ℕ)
    (cap:Real.log (roll e v.s (v.stop-v.s))-Real.log (1/4)≤A^600*2^40) :
    7/8≤((T.rawPath A i).map (fun w=>1-w.rawFraction)).prod :=
  surviving big _ (by norm_num) (actualPath a e top low unit big tree tests0 i) cap

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif Drawdown MixedPilot
noncomputable section

lemma lowOne {A S a h q P:ℝ} (big:2^20≤A) (sp:0<S) (ap:0<a) (qp:A^440≤q)
    (hp:0<h) (hard:q*h≤S+2*a) (cut:a≤S) (cash:31*S/32≤P) :
    0≤demand S (2*a) h q/P ∧ demand S (2*a) h q/P≤1/8 := by
  let y:=demand S (2*a) h q/P
  have apos:0<A:=by linarith only [big]
  have qpos:0<q:=(pow_pos apos 440).trans_le qp
  have pp:0<P:=by linarith only [cash,sp]
  have yn:0≤y:=div_nonneg ((mul_nonneg (by norm_num : 0≤(256:ℝ)) hp.le).trans (le_max_left _ _)) pp.le
  have qq:(2:ℝ)^32≤q:=by
    have w:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)^20) big 2
    have aj:=pow_le_pow_right₀ (by linarith only [big] : 1≤A) (show 2≤440 by decide)
    linarith only [w,aj,qp]
  have u:= (div_le_one sp).mpr cut
  refine ⟨yn,?_⟩
  change y≤1/8
  rcases demandBound sp ap qpos hard cash with sq|lin
  · apply le_of_sq_le_sq _ (by norm_num)
    change q*y^2≤2^20*(a/S) at sq
    nlinarith only [sq,mul_le_mul_of_nonneg_right qq (sq_nonneg y),u]
  · change q*y≤2^14*(1+a/S) at lin
    nlinarith only [lin,mul_le_mul_of_nonneg_right qq yn,u]

lemma energyCap (a:ℕ→ℝ) {s n:ℕ} {A U:ℝ} (big:2^20≤A) (np:0<n)
    (pos:∀i,0<a i) (ub:∀i<n,a (s+i)≤U)
    (length:Real.log n≤2^36*A^600) (height:Real.log U≤2^36*A^600) :
    Real.log (roll (fun i=>a i^2) s n)-Real.log (1/4)≤A^600*2^40 := by
  have lp:0<(n:ℝ):=Nat.cast_pos.mpr np
  have up:0<U:=(pos (s+0)).trans_le (ub 0 np)
  have en:0<roll (fun i=>a i^2) s n:=roll_pos _ (fun i=>sq_pos_of_pos (pos i)) s np
  have raw:roll (fun i=>a i^2) s n ≤ n*U^2:=by
    exact (Finset.sum_le_sum (fun i hi=>pow_le_pow_left₀ (pos _).le (ub i (Finset.mem_range.mp hi)) 2)).trans_eq
      (by simp)
  have ln:=Real.log_le_log en raw
  rw [Real.log_mul lp.ne' (sq_pos_of_pos up).ne',Real.log_pow] at ln
  have cn: -Real.log (1/4)≤3:=by
    rw [←Real.log_inv,inv_div,div_one]

    simpa only [show (4:ℝ)-1=3 by norm_num] using Real.log_le_sub_one_of_pos (x:=4) (by norm_num)
  have a1:1≤A:=by linarith only [big]
  have p:1≤A^600:=one_le_pow₀ a1
  norm_num at ln
  linarith only [ln,cn,length,height,p]

lemma contraction {xs ys:List ℝ} (same:List.Forall₂ (fun actual bound=>0≤actual ∧ actual≤bound ∧ bound≤1) xs ys) :
    (ys.map (fun t=>1-t)).prod≤(xs.map (fun t=>1-t)).prod := by
  suffices h:0≤(ys.map (fun t=>1-t)).prod ∧ (ys.map (fun t=>1-t)).prod≤(xs.map (fun t=>1-t)).prod from h.2
  induction same with
  | nil=>simp
  | cons h t ih=>
    simp only [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg (by linarith only [h.2.2]) ih.1, mul_le_mul (by linarith only [h.2.1]) ih.2 ih.1 (by linarith only [h.2.1,h.2.2])⟩

lemma emit {A S a h q P u v:ℝ} (big:2^20≤A) (sp:0<S) (ap:0<a)
    (qp:A^440≤q) (hp:0<h) (hard:q*h≤S+2*a) (cut:a≤S) (cash:31*S/32≤P)
    (previous:7/8≤u) (last:v=(1-demand S (2*a) h q/P)*u) :
    3/4≤v := by
  have bound:=lowOne big sp ap qp hp hard cut cash
  rw [last]
  have next:7/8≤1-demand S (2*a) h q/P:=by linarith only [bound.2]
  have all:=mul_le_mul next previous (by norm_num:0≤(7/8:ℝ)) (by linarith only [next])
  linarith only [all]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif Drawdown
noncomputable section

lemma fractions (x:List ℝ) (xs:List Step) (p:List.Forall₂ (fun actual (bound:Step)=>0≤actual ∧ actual≤bound.rawFraction) x xs)
    (maximal : (xs.map Step.rawFraction).sum≤1/8) :
    0≤x.sum ∧ x.sum≤(xs.map Step.rawFraction).sum ∧ 7/8≤(x.map (fun f=>1-f)).prod := by
  have nn : ∀l∈x,0≤l := by
    clear maximal
    induction p with
    | nil=>simp
    | cons h t ih=>intro r hr;rcases List.mem_cons.mp hr with rfl|hm;exact h.1;exact ih r hm
  have sums : x.sum≤(xs.map Step.rawFraction).sum := by
    clear maximal nn
    induction p with
    | nil=>simp
    | cons h t ih=>simpa only [List.sum_cons,List.map_cons] using add_le_add h.2 ih
  have idmap : x.map (fun v:ℝ=>v)=x := by simp
  have maps : ((x.map (fun v:ℝ=>(⟨v,0,0⟩:Step))).map Step.rawFraction)=x := by
    rw [List.map_map];exact idmap
  have good : ∀r∈x.map (fun v:ℝ=>(⟨v,0,0⟩:Step)),0≤r.rawFraction := by
    intro r hr;obtain ⟨v,m,rfl⟩:=List.mem_map.mp hr;exact nn v m
  have prize:=unionFraction (x.map (fun v:ℝ=>(⟨v,0,0⟩:Step))) good (by rw [maps];exact sums.trans maximal)
  rw [maps,List.map_map] at prize
  change 1-x.sum≤(x.map (fun t=>1-t)).prod at prize
  exact ⟨List.sum_nonneg nn,sums,by linarith only [prize,sums,maximal]⟩

lemma paidTotal {A:ℝ} (big:2^20≤A) {lo hi:ℝ} {xs:List Step} (lp:0<lo)
    (ctl:Traced A lo xs hi) (range:Real.log hi-Real.log lo≤A^600*2^40) :
    (xs.map Step.rawFraction).sum≤1/8 := by
  have old:=envelope big xs lp ctl
  have ap:0<A:=by linarith only [big]
  have lift:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)^20) big 5
  have room:(8:ℝ)*2^20*2^40≤A^5:=by norm_num at lift ⊢;linarith only [lift]
  apply le_of_mul_le_mul_left (a:=A^605) _ (pow_pos ap _)
  nlinarith only [old,range,mul_le_mul_of_nonneg_right room (pow_nonneg ap.le 600)]

lemma liveRaw {a e top:ℕ→ℝ} (raw:∀i,1/2≤a i) (unit:∀i,e i=(a i)^2) {A:ℝ} (big:2^20≤A)
    {v:Span} {T:Layout a e v} (compiled:Exact a e top A T)
    (src:tests a e v.s (v.stop-v.s) (v.q-A^440)) (i:ℕ)
    (cap:Real.log (roll e v.s (v.stop-v.s))-Real.log (1/4)≤A^600*2^40)
    (f:List ℝ) (trace:List.Forall₂ (fun x (s:Step)=>0≤x ∧ x≤s.rawFraction) f (T.rawPath A i))
    {lam rawStart x:ℝ} (low:7/8≤lam) (start:0≤rawStart) (line:x=rawStart*lam*(f.map (fun v=>1-v)).prod) :
    (3/4)*rawStart≤x := by
  have paid:=paidTotal big (by norm_num) (actualPath a e top raw unit big compiled src i) cap
  have ke:= (fractions f (T.rawPath A i) trace paid).2.2
  have gt:= mul_le_mul low ke (by norm_num) (by linarith only [low])
  rw [line,mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left gt start,start]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif Drawdown MixedPilot
noncomputable section

def siteFraction (a : ℕ→ℝ) (A : ℝ) (i : ℕ) (f : Site) : ℝ :=
  match f.kind with
  | .step => if f.domain.s ≤ i ∧ i < f.beginning then
      exposure A (roll a f.domain.s (f.beginning-f.domain.s)) (a f.beginning) f.domain.q else 0
  | _ => 0

lemma exposureNonnegative {S a q A : ℝ} (sl : 0≤S) : 0≤exposure A S a q := by
  unfold exposure
  split
  · apply div_nonneg _ (by positivity)
    exact (mul_nonneg (by norm_num : (0:ℝ)≤32) (Real.sqrt_nonneg _)).trans ((le_max_left ..).trans (le_max_right ..))
  · exact le_rfl

lemma feeNonnegative (a : ℕ→ℝ) (pos : ∀i,0≤a i) (A : ℝ) (i : ℕ) (f : Site) :
    0≤siteFraction a A i f := by
  unfold siteFraction
  cases f.kind <;> simp only
  all_goals first | exact le_rfl | split
  · apply exposureNonnegative
    exact Finset.sum_nonneg fun _ _=>pos _
  · exact le_rfl

lemma coversSites {a e top : ℕ→ℝ} {A : ℝ} {v : Span} {T : Layout a e v}
    (tree : Exact a e top A T) : ∀f∈T.sites,v.s≤f.domain.s ∧ f.domain.stop≤v.stop := by
  induction tree with
  | single => simp [Layout.sites]
  | low => simp [Layout.sites]
  | split _ _ _ _ _ _ _ il ir =>
    intro f hf
    rcases List.mem_append.mp hf with hl|hr
    · have :=il f hl;dsimp [span] at this ⊢;omega
    · have :=ir f hr;dsimp [span] at this ⊢;omega
  | quiet _ _ _ _ ih =>
    intro f hf;rcases List.mem_append.mp hf with old|fresh
    · have :=ih f old;dsimp [span] at this ⊢;omega
    obtain rfl := List.mem_singleton.mp fresh;exact ⟨le_rfl,le_rfl⟩
  | choice _ _ _ _ _ ih =>
    intro f hf;rcases List.mem_append.mp hf with old|fresh
    · have :=ih f old;dsimp [span] at this ⊢;omega
    obtain rfl := List.mem_singleton.mp fresh;exact ⟨le_rfl,le_rfl⟩

lemma outsideSum {a e top : ℕ→ℝ} {A : ℝ} {v : Span} {T : Layout a e v}
    (tree : Exact a e top A T) (i : ℕ) (off : i < v.s ∨ v.stop ≤ i) :
    (T.sites.map (siteFraction a A i)).sum=0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  have bounds := coversSites tree f hf
  unfold siteFraction
  cases kind : f.kind with
  | atom | coin => rfl
  | step =>
    apply ite_eq_right
    simp only [Site.beginning,kind]
    omega

lemma calendarBill {a e top : ℕ→ℝ} {A : ℝ} {v : Span} {T : Layout a e v}
    (pos:∀j,0≤a j) (tree : Exact a e top A T) (i : ℕ) :
    (T.sites.map (siteFraction a A i)).sum≤((T.rawPath A i).map Step.rawFraction).sum := by
  induction tree with
  | single | low => simp [Layout.sites,Layout.rawPath,siteFraction]
  | @split s k l q hk hl h st ek LL RR lt rt il ir =>
    simp only [Layout.sites,Layout.rawPath,List.map_append,List.sum_append]
    split
    next h =>
      rw [outsideSum rt i (Or.inl h),add_zero];exact il
    next h =>
      rw [outsideSum lt i (Or.inr (Nat.le_of_not_gt h)),zero_add];exact ir
  | @quiet s m q h data high off child tree ih =>
    simp only [Layout.sites,Layout.rawPath,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,siteFraction,Site.beginning,span,Nat.add_succ_sub_one,Nat.add_sub_cancel_left]
    apply add_le_add ih
    split
    · rfl
    · apply exposureNonnegative
      exact Finset.sum_nonneg fun _ _=>pos _
  | choice _ _ _ _ _ ih =>
    simpa only [Layout.sites,Layout.rawPath,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,siteFraction,add_zero] using ih

def spent (a : ℕ→ℝ) (A : ℝ) (xs : List Site) (i t : ℕ) :=
  (xs.map (fun f=>if f.domain.stop≤t then siteFraction a A i f else 0)).sum

lemma spentBound (a e top : ℕ→ℝ) (raw : ∀i,1/2≤a i) (unit : ∀i,e i=a i^2) {A : ℝ}
    (big : 2^20≤A) {v : Span} {T : Layout a e v} (tree : Exact a e top A T)
    (src : tests a e v.s (v.stop-v.s) (v.q-A^440))
    (cap : Real.log (roll e v.s (v.stop-v.s))-Real.log (1/4)≤A^600*2^40) (i t : ℕ) :
    spent a A T.sites i t≤1/8 := by
  have nn : ∀j,0≤a j := fun j=>le_trans (by norm_num) (raw j)
  apply le_trans _ ((calendarBill nn tree i).trans (paidTotal big (by norm_num)
    (actualPath a e top raw unit big tree src i) cap))
  have bound (xs:List Site) : spent a A xs i t≤(xs.map (siteFraction a A i)).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons f fs ih =>
      change (if f.domain.stop≤t then _ else 0)+_≤_+_
      apply add_le_add _ ih
      split
      · rfl
      · exact feeNonnegative a nn A i f
  exact bound _

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif Drawdown
noncomputable section

structure PriceTags where
  cost : ℕ→ℕ→ℝ
  free : ∀i t,0≤cost i t
  monotone : ∀i,Monotone (cost i)
  cap : ∀i t,cost i t≤1/8

lemma timedMonotone (a : ℕ→ℝ) (pos : ∀j,0≤a j) (A : ℝ) (i : ℕ) (f : Site) {s t : ℕ} (st:s≤t) :
    (if f.domain.stop≤s then siteFraction a A i f else 0)≤
      (if f.domain.stop≤t then siteFraction a A i f else 0) := by
  by_cases hs : f.domain.stop≤s
  · simp [hs,hs.trans st]
  by_cases ht : f.domain.stop≤t
  · simpa [hs,ht] using feeNonnegative a pos A i f
  · simp [hs,ht]

lemma spentMono (a : ℕ→ℝ) (pos : ∀j,0≤a j) (A : ℝ) (xs : List Site) (i : ℕ) :
    Monotone (spent a A xs i) := by
  intro s t st
  induction xs with
  | nil => exact le_rfl
  | cons f xs ih => exact add_le_add (timedMonotone a pos A i f st) ih

lemma spendAt (a : ℕ→ℝ) (pos : ∀j,0≤a j) (A : ℝ) {xs : List Site} (i : ℕ) (f : Site)
    (mem:f∈xs) {s t : ℕ} (early:s<f.domain.stop) (later:f.domain.stop≤t) :
    spent a A xs i s+siteFraction a A i f≤spent a A xs i t := by
  induction xs with
  | nil => simp at mem
  | cons g xs ih =>
    change ((_+spent a A xs i s)+siteFraction a A i f)≤_+spent a A xs i t
    rcases List.mem_cons.mp mem with rfl|tail
    · simp only [Nat.not_le_of_lt early,later,ite_false,ite_true,zero_add]
      linarith only [spentMono a pos A xs i (early.le.trans later)]
    have pre := timedMonotone a pos A i g (early.le.trans later)
    linarith only [pre,ih tail]

def fundingTags (a e top : ℕ→ℝ) (raw : ∀i,1/2≤a i) (unit : ∀i,e i=a i^2) {A : ℝ}
    (big : 2^20≤A) {v : Span} {T : Layout a e v} (tree : Exact a e top A T)
    (src : tests a e v.s (v.stop-v.s) (v.q-A^440))
    (cap : Real.log (roll e v.s (v.stop-v.s))-Real.log (1/4)≤A^600*2^40) : PriceTags where
  cost := spent a A T.sites
  free := by
    intro i t;apply List.sum_nonneg;intro x hx
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hx
    split
    · exact feeNonnegative a (fun j=>le_trans (by norm_num) (raw j)) A i f
    · exact le_rfl
  monotone := spentMono a (fun j=>le_trans (by norm_num) (raw j)) A T.sites
  cap := spentBound _ _ _ raw unit big tree src cap

def Live (tags : PriceTags) (b : ℝ) (l u t : ℕ) (xs : List (ℝ×ℝ)) :=
  ∀x∈xs,∃ i, l ≤ i ∧ i < u ∧ b*(1-tags.cost i t)≤x.1

lemma Live.future {tags : PriceTags} {b : ℝ} {l u t l' u' t' : ℕ} {xs : List (ℝ×ℝ)}
    (h : Live tags b l u t xs) (bp : 0≤b) (lo : l'≤l) (hi : u≤u') (later:t≤t') :
    Live tags b l' u' t' xs := by
  intro x hx
  obtain ⟨i,edge,finish,price⟩ := h x hx
  exact ⟨i,lo.trans edge,finish.trans_le hi,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (tags.monotone i later) 1) bp).trans price⟩

lemma Live.join {tags : PriceTags} {b : ℝ} {l u t : ℕ} {xs ys : List (ℝ×ℝ)}
    (hx : Live tags b l u t xs) (hy : Live tags b l u t ys) : Live tags b l u t (xs++ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

lemma bornFloor (tags : PriceTags) {b : ℝ} (bp : 0≤b) (l u t : ℕ) (lu : l<u)
    (xs : List (ℝ×ℝ)) (fresh : ∀x∈xs,b≤x.1) : Live tags b l u t xs := by
  intro x hx
  exact ⟨l,le_rfl,lu,le_trans (by nlinarith only [mul_nonneg bp (tags.free l t)]) (fresh x hx)⟩

lemma Live.amount {tags : PriceTags} {b : ℝ} {l u t : ℕ} {xs : List (ℝ×ℝ)}
    (h : Live tags b l u t xs) (bp : 0≤b) : ∀x∈xs,(7/8)*b≤x.1 := by
  intro x hx
  obtain ⟨i,_,_,q⟩:=h x hx
  nlinarith only [q,mul_le_mul_of_nonneg_left (tags.cap i t) bp]

lemma Live.crop {tags : PriceTags} {b r : ℝ} {l u t newT : ℕ} {xs : List (ℝ×ℝ)}
    (h : Live tags b l u t xs) (bp : 0≤b) (rp : 0≤r) (ru : r≤1)
    (paid : ∀ i, l ≤ i → i < u → tags.cost i t+(1-r)≤tags.cost i newT) :
    Live tags b l u newT (xs.map (fun x=>(r*x.1,x.2))) := by
  intro x hx;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
  obtain ⟨i,low,high,price⟩:=h w hw
  refine ⟨i,low,high,?_⟩
  have charge := mul_le_mul_of_nonneg_left (paid i low high) bp
  have more := mul_nonneg (sub_nonneg.mpr ru) (mul_nonneg bp (tags.free i t))
  nlinarith only [charge,more,mul_le_mul_of_nonneg_left price rp]

end
end LogisticRenewal.PilotLedger.Snapshot
