import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalCalendar

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (stream index pushAux pushStructure streamSpan)
noncomputable section

lemma Atomic.raw {a : ℕ → ℝ} {pos : ∀i,0<a i} {s t : ℕ} {B : Block}
    (hb : Atomic a pos s t B) :
    a (t-1)≤B.tree.mass ∧ (a (t-1))^2≤B.tree.energy := by
  obtain ⟨k,kl⟩ := Nat.exists_eq_succ_of_ne_zero hb.source.length_pos.ne'
  have lt : s<t := by have := hb.source.length_pos;omega
  have eq : s+k=t-1 := by omega
  rw [hb.source.mass,hb.source.energy,kl,←eq]
  exact ⟨Finset.single_le_sum (f:=fun i=>a (s+i)) (fun i _=>(pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_self k)),
    Finset.single_le_sum (f:=fun i=>(a (s+i))^2) (fun i _=>sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩

lemma allPrices {a : ℕ → ℝ} (pos : ∀i,0<a i) {n : ℕ} {C D : ℝ}
    (np : 0<n) (one : 1≤D) (src : tests a (fun i=>a i^2) 0 n (C-D)) :
    ∀j≤n,rent (stream a pos 0 [] j)≤C := by
  have same : LowLocal.eOne a=(fun i=>a i^2) := by funext i;simp [LowLocal.eOne,pulseEnergy]
  have changeSrc : tests a (LowLocal.eOne a) 0 n (C-D) := same ▸ src
  have extended := LowLocal.extend np changeSrc
  intro j jn
  apply PilotFrontier.Frozen.streamRent
  intro l bound v vp vm
  have lim := extended l (by omega) v vp vm
  rw [same] at lim
  linarith only [lim,one]

def reading {a : ℕ → ℝ} {pos : ∀i,0<a i} (f : Site) :=
  let atom := nominal a pos f.beginning f.domain.stop
  let z := a (f.domain.stop-1)
  match f.kind with
  | .atom => if atom.tree.mass≤2*z then atom.tree.height else z
  | _ => z

lemma readingAbove {a : ℕ → ℝ} {pos : ∀i,0<a i} (f : Site)
    (valid : Atomic a pos f.beginning f.domain.stop (nominal a pos f.beginning f.domain.stop)) :
    (nominal a pos f.beginning f.domain.stop).tree.height≤reading (pos:=pos) f := by
  rcases f with ⟨u,k⟩
  cases k <;> simp only [reading]
  · split <;> first | exact le_rfl | exact valid.last
  · exact valid.last
  · exact valid.last

structure Page (n : ℕ) (a : ℕ → ℝ) (C : ℝ) (pos : ∀i,0<a i) (f : Site) (L : List (Slot n a C)) where
  id : Fin n
  time : (id:ℕ)+1=f.domain.stop
  point : Atomic a pos f.beginning f.domain.stop (nominal a pos f.beginning f.domain.stop)
  step : PoolResult L (nominal a pos f.beginning f.domain.stop) id (reading (pos:=pos) f)

def Page.after {n a C pos f L} (p : @Page n a C pos f L) := p.step.head::p.step.rest

structure Aligned {n : ℕ} {a : ℕ → ℝ} {C : ℝ} (pos : ∀i,0<a i) (j : ℕ) (L : List (Slot n a C)) : Prop where
  nominal : bins L=stream a pos 0 [] j
  seen : ∀X∈L,X.right≤j
  intervals : separated L

lemma makePage {n : ℕ} {a top : ℕ → ℝ} {C D A : ℝ} (pos : ∀i,0<a i) {f : Site}
    (data : ValidSite a top A f) (ready : Ready a pos C D f.domain) (dp : 16≤D)
    (cp : 0<C) (large : ∀i,1≤a i) (en : f.domain.stop≤n)
    (cash : rent (stream a pos 0 [] f.domain.stop)≤C)
    {L : List (Slot n a C)} (old : Aligned pos f.beginning L) :
    ∃ p : Page n a C pos f L, Aligned pos f.domain.stop p.after := by
  let B := nominal a pos f.beginning f.domain.stop
  have h := data.atom ready dp
  have active := h.source.length_pos
  let i : Fin n := ⟨f.domain.stop-1,by omega⟩
  have endp : (i:ℕ)+1=f.domain.stop := by dsimp only [i];omega
  let Z := (pushAux (bins L) B).2
  have nl : Z::(pushAux (bins L) B).1=stream a pos 0 [] f.domain.stop := by
    change index (bins L) B=_
    rw [old.nominal,h.layout]
  have cap : Z.rent≤C := by
    rw [←nl] at cash
    have rr (m : List Block) : 0≤rent m := by
      induction m with
      | nil => exact le_rfl
      | cons A m ih => exact add_nonneg ih (div_nonneg (sq_nonneg _) A.energy_pos.le)
    change rent _+Z.rent≤C at cash
    linarith only [rr (pushAux (bins L) B).1,cash]
  obtain ⟨p⟩ := nominalPop L B i (reading (pos:=pos) f) (old.nominal ▸ (streamSpan a pos 0 f.beginning).2)
      old.intervals (fun X hx=>(old.seen _ hx).trans (by dsimp only [i];omega))
      cp ((large _).trans h.raw.1) cap h.raw.2 (readingAbove f h) (h.last.trans h.raw.1)
  let frame : Page n a C pos f L := ⟨i,endp,h,p⟩
  refine ⟨frame,⟨?_,?_,p.sep⟩⟩
  · change p.head.block::bins p.rest=_
    rw [p.nominal,p.popped]
    exact nl
  · intro X hx
    rcases List.mem_cons.mp hx with rfl|hX
    · rw [p.interval.2,endp]
    · exact (p.behind X hX).trans (by omega)

inductive Plan {n : ℕ} {a : ℕ → ℝ} {C : ℝ} (pos : ∀i,0<a i) :
    List (Slot n a C) → List Site → List (Slot n a C) → Type
  | done (L) : Plan pos L [] L
  | more {L F x xs} (head : Page n a C pos x L) (tail : Plan pos head.after xs F) : Plan pos L (x::xs) F

lemma Timed.assemble {a top : ℕ → ℝ} (pos : ∀i,0<a i) {s t n : ℕ} {A C D : ℝ} {xs : List Site}
    (times : Timed s xs t) (valid : ∀f∈xs,ValidSite a top A f ∧ Ready a pos C D f.domain)
    (dp : 16≤D) (cp : 0<C) (amp : ∀i,1≤a i) (price : ∀k≤n,rent (stream a pos 0 [] k)≤C)
    (time : t≤n) {L : List (Slot n a C)} (old : Aligned pos s L) :
    ∃ F, Nonempty (Plan pos L xs F) ∧ Aligned pos t F := by
  have progress {i j : ℕ} {l : List Site} (v : Timed i l j) : i≤j := by
    induction v with
    | nil => exact le_rfl
    | cons _ _ rise _ ih => exact rise.le.trans ih
  induction times generalizing L with
  | nil => exact ⟨_,⟨.done L⟩,old⟩
  | @cons s m t f R start stop adv rest go =>
    obtain ⟨data,ready⟩ := valid f (List.mem_cons_self ..)
    have inside := (progress rest).trans time
    obtain ⟨frame,aligned⟩ := makePage pos data ready dp cp amp (stop ▸ inside)
      (price _ (stop ▸ inside)) (start ▸ old)
    obtain ⟨F,⟨plan⟩,last⟩ := go (fun f hf=>valid _ (List.mem_cons_of_mem _ hf)) time (stop ▸ aligned)
    exact ⟨F,⟨.more frame plan⟩,last⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ}

def rootList (L : List (Slot n a C)) (i : Fin L.length) := (L.get i).root.moment

def ratesAt (L : List (Slot n a C)) (select : Slot n a C → Bool) (i : Fin L.length) :=
  if select (L.get i) then 1/(rootList L i).height else 0

def weights (L : List (Slot n a C)) (select : Slot n a C → Bool) := Frozen.mix (rootList L) (ratesAt L select)

lemma separatedRoots (L : List (Slot n a C)) (sep : separated L) :
    Frozen.Separate (rootList L) := by
  apply Frozen.separate_intervals (fun i:Fin n=>i.val) _ _ _
    (fun i=>(L.get i).root.support)
  intro i j ij
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact Or.inr (List.pairwise_iff_getElem.mp sep i j i.isLt j.isLt lt)
  · exact Or.inl (List.pairwise_iff_getElem.mp sep j i j.isLt i.isLt gt)

lemma rentList (L : List (Slot n a C)) :
    ∑i,(rootList L i).mass/(rootList L i).height=rent (bins L) := by
  have m : (∑i,(rootList L i).mass/(rootList L i).height)=(L.map (fun X=>X.block.rent)).sum := by
    simp only [rootList,←Slot.m,←Slot.h,Block.width]
    exact sumGet L (fun X=>X.block.tree.mass/X.block.tree.height)
  rw [m]
  clear m
  induction L with
  | nil => rfl
  | cons A L ih =>
    change A.block.rent+(L.map (fun X=>X.block.rent)).sum=rent (bins L)+A.block.rent
    rw [ih];ring

lemma observed (L : List (Slot n a C)) (select : Slot n a C → Bool) (x : Fin n → ℝ)
    (cash : Fin L.length → ℝ) {bias : ℝ} (bn : 0≤bias)
    (sep : separated L) (price : rent (bins L)≤C)
    (valid : ∀k,cash k≤Frozen.dot (rootList L k).weight x+bias*(rootList L k).mass) :
    (∀j,0≤weights L select j) ∧ Frozen.square (weights L select) (fun i=>a i)≤3*C ∧
      (∑i,ratesAt L select i*cash i)≤Frozen.dot (weights L select) x+bias*C := by
  apply Frozen.query _ _ _ _ _ (fun i=>(L.get i).root.valid) (separatedRoots L sep) _ ((rentList L).trans_le price) bn valid
  intro i
  have pos := (one_div_pos.mpr (L.get i).root.valid.height_pos).le
  unfold ratesAt;split
  · exact ⟨pos,le_rfl⟩
  · exact ⟨le_rfl,pos⟩

def afterMap {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L) :=
  weights p.after (fun _=>true)

def insideMap {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)} (_p : Page n a C pos f L) :=
  weights L (fun X=>decide (f.domain.s≤X.left))

def Page.maps {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L) :
    Finset (Fin n → ℝ) := by classical exact {afterMap p,insideMap p}

lemma Page.few {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L) :
    p.maps.card≤2 := by
  classical
  exact Finset.card_le_two

lemma Page.mapPaid {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (before : separated L) (original : rent (bins L)≤C) (after : rent (bins p.after)≤C) :
    ∀w∈p.maps,(∀j,0≤w j) ∧ Frozen.square w (fun i=>a i)≤3*C := by
  classical
  intro w hw
  have obs (s : List (Slot n a C)) (mask : Slot n a C→Bool) (sep : separated s) (price : rent (bins s)≤C) :
      (∀j,0≤weights s mask j) ∧ Frozen.square (weights s mask) (fun i=>a i)≤3*C := by
    have b := observed s mask (fun _=>0) (fun _=>0) (show (0:ℝ)≤0 by rfl) sep price (fun k=>by simp [Frozen.dot])
    exact ⟨b.1,b.2.1⟩
  simp only [Page.maps,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact obs p.after _ p.step.sep after
  · exact obs L _ before original

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i}
variable {L F : List (Slot n a C)} {xs : List Site}

def Plan.tests : {L F : List (Slot n a C)} → {xs : List Site} → Plan pos L xs F → Fin n → Finset (Fin n→ℝ)
  | _,_,_,.done _,_ => ∅
  | _,_,_,.more p tail,j => if j=p.id then p.maps else tail.tests j

lemma Plan.few (P : Plan pos L xs F) (j : Fin n) : (P.tests j).card≤2 := by
  induction P with
  | done => simp [Plan.tests]
  | more h t ih => simp only [Plan.tests];split;exact h.few;exact ih

lemma Page.aligned {f : Site} (p : Page n a C pos f L) (old : Aligned pos f.beginning L) :
    Aligned pos f.domain.stop p.after := by
  constructor
  · change p.step.head.block::bins p.step.rest=_
    rw [p.step.nominal,p.step.popped,old.nominal,p.point.layout];rfl
  · intro X hx
    rcases List.mem_cons.mp hx with rfl|mem
    · rw [p.step.interval.2,p.time]
    · exact (p.step.behind _ mem).trans (p.time ▸ Nat.le_succ _)
  · exact p.step.sep

lemma Timed.increasing {i j : ℕ} {l : List Site} (v : Timed i l j) : i≤j := by
  induction v with
  | nil => exact le_rfl
  | cons _ _ lt _ ih => exact lt.le.trans ih

lemma Plan.safeMaps {s t : ℕ} (P : Plan pos L xs F) (clock : Timed s xs t)
    (old : Aligned pos s L) (cash : ∀j≤t,rent (PilotFrontier.Frozen.stream a pos 0 [] j)≤C) :
    ∀j:Fin n,∀w∈P.tests j,(∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C := by
  induction P generalizing s with
  | done => simp [Plan.tests]
  | more p tail ih =>
    cases clock with
    | cons first last advances remainder =>
      have seen := first ▸ old
      have after := p.aligned seen
      have sub := remainder.increasing
      intro j w hw
      by_cases yes : j=p.id
      · have prior := cash _ (advances.le.trans sub)
        have next := cash _ sub
        rw [←first,←seen.nominal] at prior
        rw [←last,←after.nominal] at next
        exact p.mapPaid seen.intervals prior next _ (by simpa only [Plan.tests,ite_eq_left yes] using hw)
      · exact ih remainder (last ▸ after) j w (by simpa only [Plan.tests,ite_eq_right yes] using hw)

def exposed (L : List (Slot n a C)) (i : ℕ) :=
  Finset.univ.biUnion (fun k:Fin L.length=>(L.get k).root.history.exposed i)

lemma exposedIff (L : List (Slot n a C)) (i : ℕ) (j : Fin n) :
    j∈exposed L i ↔ ∃X∈L,j∈X.root.history.exposed i := by
  simp only [exposed,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,mem⟩;exact ⟨_,List.get_mem ..,mem⟩
  · rintro ⟨X,hX,mem⟩;obtain ⟨k,id⟩ := List.mem_iff_get.mp hX;exact ⟨k,id ▸ mem⟩

lemma Page.included {f : Site} (p : Page n a C pos f L) (i : ℕ) :
    exposed L i ⊆ exposed p.after i := by
  intro j mem
  obtain ⟨X,hX,hit⟩ := (exposedIff _ _ _).mp mem
  apply (exposedIff _ _ _).mpr
  rw [p.step.split] at hX
  rcases List.mem_append.mp hX with g|r
  · obtain ⟨k,hk⟩ := List.mem_iff_get.mp g
    have live : X.root.history.top.live i := by
      by_contra off
      simp [Frozen.invisible X.root.history off] at hit
    have shape := p.step.head.root.ancestry
    rw [p.step.ancestry] at shape
    have edge := (shape.2.1 k).2
    change cut p.step.rest ≤ (p.step.gone.get k).left ∧ (p.step.gone.get k).right ≤ (p.id:ℕ)+1 at edge
    rw [hk] at edge
    have top : cut p.step.rest ≤ i ∧ i<(p.id:ℕ)+1 := ⟨edge.1.trans live.1,live.2.trans_le edge.2⟩
    refine ⟨p.step.head,List.mem_cons_self ..,?_⟩
    rw [p.step.ancestry]
    simp only [Frozen.History.exposed,Frozen.Interval.live,top,ite_true,Finset.mem_insert,Finset.mem_biUnion,
      Finset.mem_univ,true_and]
    exact Or.inr ⟨k,hk ▸ hit⟩
  · exact ⟨X,List.mem_cons_of_mem _ r,hit⟩

lemma Page.atRisk {f : Site} (p : Page n a C pos f L) (i : ℕ)
    (bound : p.step.head.left ≤ i ∧ i<f.domain.stop) : p.id∈exposed p.after i := by
  apply (exposedIff _ _ _).mpr
  refine ⟨p.step.head,List.mem_cons_self ..,?_⟩
  have zone : cut p.step.rest ≤ i ∧ i<(p.id:ℕ)+1 := ⟨p.step.interval.1 ▸ bound.1,bound.2.trans_eq p.time.symm⟩
  rw [p.step.ancestry]
  simp [Frozen.History.exposed,Frozen.Interval.live,zone]

lemma Plan.cover (P : Plan pos L xs F) (i : ℕ) : exposed L i ⊆ exposed F i := by
  induction P with
  | done => exact fun _ m=>m
  | more p _ ih => exact (p.included i).trans ih

def cuts (P : Plan pos L xs F) (i : ℕ) : Finset (Fin n → ℝ) := by
  classical exact (exposed F i).biUnion P.tests

lemma Plan.invoice {T : Layout a (fun i=>a i^2) (span 0 n C)} {A : ℝ} {top : ℕ→ℝ}
    (P : Plan pos L xs F) (np : 0<n) (big : 2^20≤A) (cc : C≤2^85*A^894)
    (c1 : 1≤C) (x : Exact a (fun i=>a i^2) top A T) (pay : T.Paid (1+A^330) (A^880))
    (sep : T.disjoint) (under : ∀i,top i≤a i) (cost : ∀j,∀w∈P.tests j,(∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C)
    (sorted : separated F) (logs : ∀X∈F,Real.log X.root.moment.mass≤A^800) (i : ℕ) :
    let move := lottery a np
    let test (w : Fin n→ℝ) := Frozen.angular T.chronology (clockId np) move Draws.book w (fun i=>a i)
      (by linarith only [big] : 0<A)
    (∀w∈cuts P i,∀e∈T.chronology, Switch.VarianceBound (test w).scale (test w).score (move e) ((test w).variance (move e))) ∧
    (∑w∈cuts P i,(test w).cost (T.chronology.map move))≤A^3000*Real.exp (-(A^240)) := by
  classical
  intro move test
  have bound j w (mem:w∈P.tests j) := priceLaw np big cc x pay sep pos under w (cost j w mem).1 (cost j w mem).2
  constructor
  · intro w mem
    obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp mem
    exact (bound j w hit).1
  · have apart (k l : Fin F.length) (ne:k≠l) :
        ¬(F.get k).root.history.top.live i ∨ ¬(F.get l).root.history.top.live i := by
      by_cases both : (F.get k).root.history.top.live i
      · right;intro other
        obtain ⟨k0,k1⟩:=both;obtain ⟨l0,l1⟩:=other
        rcases lt_or_gt_of_ne ne with kl|lk
        · have gap := List.pairwise_iff_getElem.mp sorted k l k.isLt l.isLt kl
          exact l1.not_ge (gap.trans k0)
        · have gap := List.pairwise_iff_getElem.mp sorted l k l.isLt k.isLt lk
          exact k1.not_ge (gap.trans l0)
      · exact Or.inl both
    change _ ≤ _
    have one : 1≤A := by linarith only [big]
    have two : 2≤A^3000 := (show 2≤A by linarith only [big]).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤3000 by decide))
    simpa only [cuts,exposed,Finset.biUnion_biUnion,Frozen.alarms] using Frozen.entire_cost (fun k:Fin F.length=>(F.get k).root) P.tests i big cc c1 apart
      (fun k=>logs _ (List.get_mem ..)) (fun _ j _=> (Nat.cast_le.mpr (P.few j)).trans (by simpa using two))
      (fun w=>(test w).cost (T.chronology.map move)) (fun _ j _ w mem=>(bound j w mem).2)

end
end LogisticRenewal.PilotLedger.Snapshot
