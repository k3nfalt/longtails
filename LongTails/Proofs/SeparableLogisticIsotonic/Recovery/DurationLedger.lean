import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RegisteredExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceRegister

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def underClock (a : ℕ→ℝ) (pos : ∀i,0<a i) (sites : List Site) (r : Register) (K s : ℕ) :=
  ∀k,k≤s → boundary sites k → r.rawAt a pos k≤K*k

lemma clockZero (a : ℕ→ℝ) (pos : ∀i,0<a i) (r : Register) (sites : List Site) (K : ℕ) :
    underClock a pos sites r K 0 := by
  intro k e _
  obtain rfl := Nat.eq_zero_of_le_zero e
  rfl

lemma nextClock {xs : List Site} (time : Timed 0 xs n) {f : Site} (mem:f∈xs)
    {L : List (Slot n a C)} (p : Page n a C pos f L) (r : Register) (v : Saved p.step.head.block)
    (K : ℕ) (before : underClock a pos xs r K f.beginning)
    (charge : ∃k,boundary xs k ∧ k≤f.beginning ∧
      (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop≤r.rawAt a pos k+K*(f.domain.stop-k)) :
    underClock a pos xs (r.write p.id p.step.head.block v) K f.domain.stop := by
  intro j endj legal
  have rise := (time.siteBounds.2 f mem).2.1
  rcases endj.lt_or_eq with early|rfl
  · have le : j≤f.beginning := by
      by_contra! lt
      rcases legal with rfl|⟨g,mg,eq⟩
      · omega
      rcases time.compareSites mem mg with rfl|order|order
      · omega
      · have := (time.siteBounds.2 _ mg).2.1;omega
      · omega
    rw [r.pastDates a pos _ _ _ _ (by have := p.time;omega)]
    exact before j le legal
  · obtain ⟨k,atK,short,room⟩ := charge
    have prev := before k short atK
    calc
      _ ≤ _ := room
      _ ≤ K*k+K*(f.domain.stop-k) := Nat.add_le_add_right prev _
      _ = _ := by rw [←Nat.mul_add];congr 1;omega

lemma relativeClock {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (ok : measurable L) (r : Register)
    (v : Saved p.step.head.block) (K : ℕ)
    (hw : v.cell.tree.word.length≤r.liveSize p.step.gone+K*(f.domain.stop-f.beginning)) :
    (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop≤
      r.rawAt a pos f.beginning+K*(f.domain.stop-f.beginning) := by
  rw [r.writeSize p old ok,r.readDate old ok,congrArg r.liveSize p.step.split,r.sizeAppend]
  omega

lemma restoredClock {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (ok : measurable L) (r : Register)
    (v : Saved p.step.head.block) (k K : ℕ)
    (hw : r.liveSize p.step.rest+v.cell.tree.word.length≤r.rawAt a pos k+K*(f.domain.stop-k)) :
    (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop≤
      r.rawAt a pos k+K*(f.domain.stop-k) := by rwa [r.writeSize p old ok]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

inductive Meter (all : List Site) (K : ℕ) :
    {L F : List (Slot n a C)} → {xs : List Site} → Plan pos L xs F→Register→Register→Prop
  | done (L : List (Slot n a C)) (r : Register) : Meter all K (.done L) r r
  | more {L F : List (Slot n a C)} {f xs} {r t : Register}
      {p : Page n a C pos f L} {tail : Plan pos p.after xs F}
      (v : Saved p.step.head.block)
      (charge : ∃k,boundary all k ∧ k≤f.beginning ∧
        (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop≤r.rawAt a pos k+K*(f.domain.stop-k))
      (rest : Meter all K tail (r.write p.id p.step.head.block v) t) :
      Meter all K (.more p tail) r t

lemma Meter.advance {all xs : List Site} {K : ℕ} {L F : List (Slot n a C)}
    {P : Plan pos L xs F} {r t : Register} (run : Meter all K P r t)
    (dates : Timed 0 all n) {s u : ℕ} (clock : Timed s xs u) (subset : ∀f∈xs,f∈all)
    (before : underClock a pos all r K s) : underClock a pos all t K u := by
  induction run generalizing s u with
  | done => cases clock; exact before
  | @more _ _ f xs r t p tail v cost rest ih =>
    cases clock with
    | cons start stop inc rem =>
      apply ih rem (fun g hg=>subset g (List.mem_cons_of_mem _ hg))
      exact stop ▸ nextClock dates (subset f List.mem_cons_self) p r v K (start ▸ before) cost

lemma Meter.output {xs : List Site} {K : ℕ} {F : List (Slot n a C)}
    {P : Plan pos [] xs F} {r t : Register} (run : Meter xs K P r t) (dates : Timed 0 xs n)
    (aligned : Aligned pos n F) (meas : measurable F) :
    (word (PilotFrontier.Frozen.actuals (t.rows F))).length≤K*n := by
  have all := run.advance dates dates (fun _ h=>h) (clockZero a pos _ _ _)
  have raw := all n le_rfl dates.lastFence
  rwa [t.readDate aligned meas] at raw

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

inductive RawJournal (all : List Site) (tags : PriceTags) (b : ℝ) :
    {L F : List (Slot n a C)} → {xs : List Site} → Plan pos L xs F→Register→Register→Prop
  | done (L : List (Slot n a C)) (r : Register) : RawJournal all tags b (.done L) r r
  | more {L F : List (Slot n a C)} {f xs} {r t : Register}
      {p : Page n a C pos f L} {tail : Plan pos p.after xs F}
      (v : Saved p.step.head.block)
      (paid : Aligned pos f.beginning L → measurable L → tagged a pos tags b all r f.beginning →
        Live tags b p.step.head.left f.domain.stop f.domain.stop v.cell.tree.word)
      (rest : RawJournal all tags b tail (r.write p.id p.step.head.block v) t) :
      RawJournal all tags b (.more p tail) r t

lemma RawJournal.finish {all xs : List Site} {tags : PriceTags} {b : ℝ} {L F : List (Slot n a C)}
    {P : Plan pos L xs F} {r t : Register} (run : RawJournal all tags b P r t)
    (dates : Timed 0 all n) {s u : ℕ} (clock : Timed s xs u) (subset : ∀f∈xs,f∈all)
    (al : Aligned pos s L) (m : measurable L) (before : tagged a pos tags b all r s) :
    tagged a pos tags b all t u := by
  induction run generalizing s u with
  | done => cases clock;exact before
  | @more _ _ f xs r t p tail v pay rest ih =>
    cases clock with
    | cons start stop inc rem =>
      have old := start ▸ al
      have te := stop ▸ p.aligned old
      have mm := p.measured old m
      apply ih rem (fun g hg=>subset g (List.mem_cons_of_mem _ hg)) te mm
      exact stop ▸ taggedAdvance dates (subset f List.mem_cons_self) p r v old m (start ▸ before) (pay old m (start ▸ before))

lemma RawJournal.output {xs : List Site} {tags : PriceTags} {b : ℝ} {F : List (Slot n a C)}
    {P : Plan pos [] xs F} {r t : Register} (run : RawJournal xs tags b P r t)
    (dates : Timed 0 xs n) (bp : 0≤b) (aligned : Aligned pos n F) (meas : measurable F) :
    ∀x∈word (t.blocks F),7/8*b≤x.1 := by
  have al : @Aligned n a C pos 0 [] := ⟨rfl,by simp,by simp [separated]⟩
  exact taggedOutput bp t dates aligned meas
    (run.finish dates dates (fun _ h=>h) al trivial (taggedZero _ _ _ _))

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Switch PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma registeredSelection {top : ℕ→ℝ} {A : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} {F : List (Slot n a C)}
    (P : Plan pos [] T.sites F) (np : 0<n) (big : 2^20≤A) (cap : C≤2^85*A^894)
    (c1 : 1≤C) (x : Exact a (fun i=>a i^2) top A T)
    (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint) (under : ∀i,top i≤a i)
    (prices : ∀j,∀w∈P.tests j,(∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C)
    (aligned : Aligned pos n F) (meas : measurable F)
    (logs : ∀X∈F,Real.log X.root.moment.mass≤A^800) :
    let move := lottery a np
    let test (w : Fin n→ℝ) := Frozen.angular T.chronology (clockId np) move Draws.book w (fun i=>a i)
      (by linarith only [big] : 0<A)
    (keep : ∀ y : Draws n, Recovery P T.chronology y (cuts P) test → Prop) →
    (∀y,Realized (T.chronology.map move) (blank n) y →
      ∃ d : Recovery P T.chronology y (cuts P) test, keep y d) →
    ∃y,∃d : Recovery P T.chronology y (cuts P) test,
      Realized (T.chronology.map move) (blank n) y ∧ keep y d ∧
      (n:ℝ)/2≤(word (PilotFrontier.Frozen.actuals (d.finish.rows F))).length := by
  classical
  intro move test keep physical
  let run y := Realized (T.chronology.map move) (blank n) y
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using (physicalCalendar x).1
  have old : @Aligned n a C pos 0 [] := ⟨rfl,by simp,by simp [separated]⟩
  let selected (y : Draws n) (h : run y) := Classical.choose (physical y h)
  let pages y := if h : run y then (selected y h).journal.pages time old trivial else noRecord time
  have risk i := P.invoice np big cap c1 x pay sep under prices aligned.intervals logs i
  obtain ⟨y,runY,kept⟩ := physicalDuration np big cap x pay sep pos under (cuts P) test
    (fun i _=> (risk i).1) (fun i _=> (risk i).2) pages (by
      intro y hy f hf k act
      have yes : run y := hy
      have result : (selected y yes).action f=some k := by
        change (if h : run y then (selected y h).journal.pages time old trivial else noRecord time).rewind f.domain.stop=some k at act
        simpa only [yes,dite_true,Deposit.pages,PagesOf.fromActions,time.decision _ hf] using act
      exact (selected y yes).cause _ hf k result)
  have yes : run y := runY
  refine ⟨y,selected y yes,runY,Classical.choose_spec (physical y yes),?_⟩
  have rowEq : (pages y).rows n=(selected y yes).finish.rawAt a pos n := by
    simp only [pages,yes,dite_true,Deposit.pages,PagesOf.fromActions]
  rw [rowEq,(selected y yes).finish.readDate aligned meas] at kept
  exact kept

end
end LogisticRenewal.PilotLedger.Snapshot
