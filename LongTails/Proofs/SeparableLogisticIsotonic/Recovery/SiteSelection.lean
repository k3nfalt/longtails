import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.BirthDuration
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalExecution

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

def Site.addressed (f : Site) (w : Entry) : Prop :=
  f.kind=.coin w ∧ f.domain=w.toSpan

lemma scheduledChoice {a e : ℕ→ℝ} {v : Span} (T : Layout a e v) (w : Entry) :
    w∈T.chronology ↔ ∃f∈T.sites,f.addressed w := by
  induction T with
  | leaf => simp [Layout.chronology,Layout.sites,Site.addressed]
  | divide _ _ _ _ _ l r =>
    simp only [Layout.chronology,Layout.sites,List.mem_append,l,r]
    constructor
    · rintro (⟨f,hf,x⟩|⟨f,hf,x⟩)
      · exact ⟨f,Or.inl hf,x⟩
      · exact ⟨f,Or.inr hf,x⟩
    · rintro ⟨f,hf,x⟩
      rcases hf with h|h
      · exact Or.inl ⟨f,h,x⟩
      · exact Or.inr ⟨f,h,x⟩
  | quiet _ _ ih =>
    simp only [Layout.chronology,Layout.sites,ih,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨f,m,x⟩;exact ⟨f,Or.inl m,x⟩
    · rintro ⟨f,m,x⟩;rcases m with h|rfl
      · exact ⟨f,h,x⟩
      · cases x.1
  | risky v _ _ ih =>
    simp only [Layout.chronology,Layout.sites,ih,List.mem_append,List.mem_singleton]
    constructor
    · rintro (⟨f,m,x⟩|rfl)
      · exact ⟨f,Or.inl m,x⟩
      · exact ⟨_,Or.inr rfl,rfl,rfl⟩
    · rintro ⟨f,m,x⟩;rcases m with h|rfl
      · exact Or.inl ⟨f,h,x⟩
      · exact Or.inr (Kind.coin.inj x.1).symm

def stated (a : ℕ→ℝ) (donors : Finset ℕ) (f : Site) : ℝ :=
  match f.kind with
  | .atom | .step => 0
  | .coin w => w.p*w.debit a-(if w.stop∈donors then w.debit a else 0)

lemma siteReadout {a top : ℕ→ℝ} {n : ℕ} {A C : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} (np : 0<n) (big : 2^20≤A)
    (x : Exact a (fun i=>a i^2) top A T) (pay : T.Paid (1+A^330) (A^880))
    (sep : T.disjoint) (pos : ∀i,0<a i) (under : ∀i,top i≤a i)
    {y : Draws n} (run : Switch.Realized (T.chronology.map (lottery a np)) (blank n) y)
    (f : Site) (hf:f∈T.sites) (id : Fin n) (tick : (id:ℕ)+1=f.domain.stop) :
    y.book id=stated a y.donors f := by
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using (physicalCalendar x).1
  have facts := exactRegister np big x pay sep pos under run
  by_cases active : id∈T.chronology.map (clockId np)
  · obtain ⟨w,mem,eq⟩ := List.mem_map.mp active
    obtain ⟨g,hg,type,face⟩ := (scheduledChoice T w).mp mem
    have cv := clockValue np mem
    have early := (eligible x w mem).before
    have stop : g.domain.stop=f.domain.stop := by rw [face];rw [eq] at cv;omega
    have same := time.atStop hg hf stop
    subst g
    rw [←eq,(facts.1 w mem).1,stated,type]
  · rw [facts.2.1 id active]
    cases ty : f.kind with
    | atom => simp [stated,ty]
    | step => simp [stated,ty]
    | coin w =>
      have valid := (physicalCalendar x).2 f hf
      cases valid with
      | single => cases ty
      | low => cases ty
      | quiet => cases ty
      | risk =>
        cases ty
        rename_i s m h q cut ideal data high mark
        have mem := (scheduledChoice T _).mpr ⟨_,hf,rfl,rfl⟩
        have val := clockValue np mem
        exfalso;apply active;apply List.mem_map.mpr
        refine ⟨_,mem,Fin.ext ?_⟩
        rw [val];dsimp [span] at tick ⊢;omega

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

def alarmBy (ws : List Entry) (y : Draws n) (g : ℕ→Finset (Fin n→ℝ)) (a : ℕ→ℝ) {A : ℝ} (ap : 0<A) (np : 0<n) :=
  coveredBy ws y g (fun w=>Frozen.angular ws (clockId np) (lottery a np) Draws.book w (fun i=>a i) ap)

structure Stage (K : PhysicalSettings a n A C R) (tags : PriceTags) (sites : List Site) (ws : List Entry)
    (y : Draws n) (g : ℕ→Finset (Fin n→ℝ)) (np : 0<n) (r : Register) (p : Page n a C pos f L) : Prop where
  state : RecordState (pos:=pos) sites tags K.K (tinyBias A) (tolerance A) (newCapital A C) y.book r f.beginning L
  clock : Timed 0 sites n
  member : f∈sites
  maps : Located g p
  ready : Ready a pos C (reserveCash A) f.domain
  price : ∀j≤n,rent (PilotFrontier.Frozen.stream a pos 0 [] j)≤C
  kind : ValidSite a (PilotFrontier.Frozen.stateHeight a pos) A f
  read : y.book p.id=stated a y.donors f
  honest : ∀w,f.kind=.coin w → w∈ws ∧ HonestCut a sites w
  tag : tags.cost=spent a A sites

def Outcome (_s : Stage K tags sites ws y g np r p) :=
  ∃v : Saved p.step.head.block,∃act,Stored p r y.book (tinyBias A) (tolerance A) (newCapital A C) v ∧
    EditReceipt p r v tags K.K K.ticks sites (alarmBy ws y g a (by linarith only [K.big]:0<A) np) act

lemma Stage.known (s : Stage K tags sites ws y g np r p) :
    boundary sites f.beginning ∧ SafePile (r.rows L) (tolerance A) (newCapital A C) ∧
    rent (bins L)≤C ∧ rent (bins p.after)≤C ∧ p.Balance := by
  have origin := s.clock.startLegal s.member
  exact ⟨origin,r.dateIs s.state.order s.state.stamps ▸ s.state.historical _ le_rfl origin,
    p.localRegular s.state.order s.price⟩

lemma Stage.qbound (s : Stage K tags sites ws y g np r p) : f.domain.q≤K.K :=
  (localLimits s.ready).2.trans K.range.2.1

lemma Stage.accept (s : Stage K tags sites ws y g np r p) (parts : PartitionAt p f.domain.s)
    (scope : f.domain.s≤f.beginning) (u : ℝ) (up : u≤a (f.domain.stop-1))
    (est : Forecast p r y.book (tinyBias A) (r.delta p.step.gone+u))
    (floor : -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤r.delta p.step.gone+u)
    (supply : rent (r.blocks parts.localRows)≤f.domain.q →
      ∃o : Offer p parts r u (newCapital A C),LocalWork p parts r tags K.K K.ticks sites
        (alarmBy ws y g a (by linarith only [K.big]:0<A) np) o.core.tree.word ∧ Radii o.core.tree.word) : Outcome s := by
  have ⟨date,physical,nom,after,bal⟩ := s.known
  have ⟨_,_,bias,ls,gs,free,room⟩ := tuningRoom K.big K.maxCost
  have money : C+tolerance A+520≤newCapital A C := by linarith only [free,room]
  have c1 : 1≤C := (one_le_pow₀ (show 1≤A by linarith only [K.big])).trans K.low
  have ends := s.clock.siteBounds.2 _ s.member
  have rentPos (l : List Block) : 0≤rent l := by
    induction l with
    | nil => rfl
    | cons B l ih => exact add_nonneg ih (div_nonneg (sq_nonneg _) B.energy_pos.le)
  let Y := r.delta p.step.gone+u
  have global := rootRoom p s.state.order ends.2.2
  have enough := clampRoom (Y:=Y) (R:=R) c1 p.step.head.block.mass_pos (global.trans K.free)
  obtain ⟨v,paid,normal|⟨mass,rolled,lost⟩⟩ := p.select parts r np (by linarith only [K.big]:0<A) ws y g s.maps
    s.ready s.state.order s.state.stamps scope s.state.read s.state.widths physical bias money nom after ls gs
    up est floor K.sourceRise.1 (fun i _=>K.sourceRise.2 i) (width K.range.1).1 enough (fun w=>LocalWork p parts r tags K.K K.ticks sites (alarmBy ws y g a (by linarith only [K.big]:0<A) np) w ∧ Radii w) supply
  · obtain ⟨core,⟨certificate,rad⟩,wordEq⟩ := normal
    obtain ⟨act,ticket⟩ := p.work parts r s.state.order s.state.stamps date s.state.real K.range.1 K.riseK v core wordEq
      s.ready.positive certificate (wordEq ▸ ((p.radiiParts parts s.state.order s.state.stamps date s.state.radii).1.join rad))
    exact ⟨v,act,paid,ticket⟩
  · have fund : p.step.head.block.rent≤C := by
      change rent (bins p.step.rest)+p.step.head.block.rent≤C at after
      linarith only [after,rentPos (bins p.step.rest)]
    obtain ⟨geometry,small⟩ := p.clampHardware tags s.state.order s.state.stamps bal v K.range.1 K.sourceRise.1 K.range.2.2
      K.range.2.1 K.amp fund floor mass rolled
    let k := p.step.head.left
    have legal := p.rollbackDate s.state.keys s.state.stamps
    have meas := tailMeasure p.step.gone p.step.rest (p.step.split ▸ s.state.stamps)
    have marker : k=sourceCount p.step.rest := p.step.interval.1.trans (durationCut _ meas).symm
    have before : k≤f.beginning := by
      have all : sourceCount L=f.beginning := by rw [sourceCount,s.state.order.nominal,sourceLength]
      have split := congrArg sourceCount p.step.split
      have eqn : sourceCount (p.step.gone++p.step.rest)=sourceCount p.step.rest+sourceCount p.step.gone := by
        simp only [sourceCount,bins,List.map_append,appendRows,List.length_append]
      rw [all,eqn] at split;omega
    have side : r.rawAt a pos k=r.liveSize p.step.rest :=
      (congrArg (r.rawAt a pos) marker).trans (r.restoreRows s.state.order _ _ p.step.split meas)
    have cost : v.cell.tree.word.length≤K.ticks*(f.domain.stop-k) :=
      (small.trans (by have := K.duration;omega : K.jumps+2≤K.ticks)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨v,some k,paid,geometry,⟨?_,?_⟩,⟨k,legal,before,?_⟩,?_,Radii.clamp rolled⟩
    · intro bad;cases bad
    · intro l eq;cases eq;exact ⟨legal,by omega,r.restoreSize p s.state.order s.state.stamps v⟩
    · rw [r.writeSize p s.state.order s.state.stamps,side];omega
    · intro l eq;cases eq;exact lost

end
end LogisticRenewal.PilotLedger.Snapshot
