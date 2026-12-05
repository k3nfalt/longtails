import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalCalendar
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SnapshotTree
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ChoiceReplay
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.MajorityDuration

namespace LogisticRenewal.PilotLedger.Snapshot

def birthClock (rewind : ℕ→Option ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 =>
    match rewind (j+1) with
    | none => birthClock rewind j ++ [j]
    | some k => birthClock rewind (min k j)
termination_by j=>j
decreasing_by all_goals omega

def birthEdit (rewind : ℕ→Option ℕ) (j : ℕ) : Edit :=
  match rewind (j+1) with
  | none => .step
  | some k => .rewind k

lemma birthCorrect (rewind : ℕ→Option ℕ) {n : ℕ}
    (legal : ∀t≤n,∀k,rewind t=some k → k<t) :
    ∀j<n,(birthEdit rewind j).correct (birthClock rewind) j := by
  intro j hj
  cases eq : rewind (j+1) with
  | none => simp [birthEdit,eq,Edit.correct,birthClock];exact fun _ h=>Or.inl h
  | some k =>
    have lim := legal (j+1) (by omega) k eq
    simp [birthEdit,eq,Edit.correct,birthClock,show k≤j by omega]

lemma birthSpan (rewind : ℕ→Option ℕ) (s m : ℕ)
    (kept : ∀j,s<j → j≤s+m → rewind j=none) :
    (birthClock rewind (s+m)).length=(birthClock rewind s).length+m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun j a b=>kept j a (by omega))
    rw [Nat.add_succ,birthClock,kept _ (by omega) (by omega)]
    simp [h,Nat.add_assoc]

def boundary (sites : List Site) (k : ℕ) : Prop := k=0 ∨ ∃f∈sites,f.domain.stop=k

lemma Timed.cover {sites : List Site} {s t : ℕ} (time : Timed s sites t) {j : ℕ}
    (lo : s<j) (hi : j≤t) : ∃f∈sites,f.beginning<j ∧ j≤f.domain.stop := by
  induction time with
  | nil => omega
  | @cons b e z f fs start stop lt rest ih =>
    by_cases early : j≤e
    · exact ⟨f,List.mem_cons_self,by omega,by omega⟩
    obtain ⟨g,h,a,b⟩ := ih (by omega) hi
    exact ⟨g,List.mem_cons_of_mem _ h,a,b⟩

lemma Timed.legal {sites : List Site} {n k : ℕ} (time : Timed 0 sites n) (hi:k≤n)
    (outside : ∀f∈sites,¬(f.beginning<k ∧ k<f.domain.stop)) : boundary sites k := by
  by_cases zero : k=0
  · exact Or.inl zero
  obtain ⟨f,h,left,right⟩ := time.cover (by omega : 0<k) hi
  exact Or.inr ⟨f,h,by have := outside f h;omega⟩

lemma Timed.beginFence {s n : ℕ} {sites : List Site} (time : Timed s sites n) :
    ∀f∈sites,f.beginning=s ∨ ∃g∈sites,g.domain.stop=f.beginning := by
  induction time with
  | nil => simp
  | @cons b e u v vs start stop lt rest ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl|mem
    · exact Or.inl start
    rcases ih f mem with eq|⟨g,hg,eq⟩
    · exact Or.inr ⟨v,List.mem_cons_self,by omega⟩
    · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,eq⟩

lemma Timed.lastFence {s t : ℕ} {sites : List Site} (time : Timed s sites t) :
    t=s ∨ ∃g∈sites,g.domain.stop=t := by
  induction time with
  | nil => exact Or.inl rfl
  | @cons b e u v vs start stop lt rest ih =>
    rcases ih with eq|⟨g,hg,eq⟩
    · exact Or.inr ⟨v,List.mem_cons_self,by omega⟩
    · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,eq⟩

lemma birthPhysical {sites : List Site} {n : ℕ} (time : Timed 0 sites n)
    (rewind : ℕ→Option ℕ) (raw : ℕ→ℕ)
    (openPage : ∀f∈sites,∀j,f.beginning<j → j<f.domain.stop → rewind j=none)
    (keep : ∀f∈sites,rewind f.domain.stop=none → f.beginning<f.domain.stop ∧
      raw f.beginning+(f.domain.stop-f.beginning)≤raw f.domain.stop)
    (restore : ∀f∈sites,∀k,rewind f.domain.stop=some k →
      boundary sites k ∧ k<f.domain.stop ∧ raw k≤raw f.domain.stop) :
    (birthClock rewind n).length≤raw n := by
  suffices all : ∀t,boundary sites t → (birthClock rewind t).length≤raw t by
    exact all n time.lastFence
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro edge
    rcases edge with rfl|⟨f,hf,eq⟩
    · simp [birthClock]
    subst t
    cases val : rewind f.domain.stop with
    | none =>
      obtain ⟨lt,room⟩ := keep f hf val
      have prev := ih _ lt (time.beginFence f hf)
      let m := f.domain.stop-f.beginning
      have sum : f.beginning+m=f.domain.stop := by dsimp [m];omega
      have span := birthSpan rewind f.beginning m (by
        intro j lo hi
        rw [sum] at hi
        rcases hi.lt_or_eq with strict|rfl
        · exact openPage f hf j lo strict
        · exact val)
      rw [sum] at span
      dsimp [m] at span
      omega
    | some k =>
      obtain ⟨legal,early,count⟩ := restore f hf k val
      have prev := ih _ early legal
      generalize eq : f.domain.stop=t at val count early ⊢
      cases t with
      | zero => omega
      | succ j =>
        simp only [birthClock,val,min_eq_left (show k≤j by omega)]
        exact prev.trans count

end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Switch
noncomputable section

structure PagesOf (sites : List Site) where
  rewind : ℕ→Option ℕ
  rows : ℕ→ℕ
  openPage : ∀f∈sites,∀j,f.beginning<j → j<f.domain.stop → rewind j=none
  keep : ∀f∈sites,rewind f.domain.stop=none → f.beginning<f.domain.stop ∧
    rows f.beginning+(f.domain.stop-f.beginning)≤rows f.domain.stop
  restore : ∀f∈sites,∀k,rewind f.domain.stop=some k →
    boundary sites k ∧ k<f.domain.stop ∧ rows k≤rows f.domain.stop

lemma PagesOf.endAt {s n j k : ℕ} {sites : List Site} (b : PagesOf sites) (time : Timed s sites n)
    (lo:s<j) (hi:j≤n) (m : b.rewind j=some k) :
    ∃f∈sites,f.domain.stop=j := by
  obtain ⟨f,hf,left,right⟩ := time.cover lo hi
  refine ⟨f,hf,?_⟩
  by_contra ne
  have bad := b.openPage f hf j left (lt_of_le_of_ne right (Ne.symm ne))
  rw [m] at bad
  contradiction

lemma PagesOf.correct {n : ℕ} {sites : List Site} (b : PagesOf sites) (time : Timed 0 sites n) :
    ∀j<n,(birthEdit b.rewind j).correct (birthClock b.rewind) j := by
  intro j hj
  cases e : b.rewind (j+1) with
  | none =>
    simp [birthEdit,e,Edit.correct,birthClock]
    exact fun _ h=>Or.inl h
  | some k =>
    obtain ⟨f,hf,eq⟩ := b.endAt time (by omega : 0<j+1) (by omega) e
    have early := (b.restore f hf k (eq ▸ e)).2.1
    simp [birthEdit,e,Edit.correct,birthClock,show k≤j by omega]

def coveredBy {n : ℕ} {J : Type*} (ws : List Entry) (y : Draws n) (cuts : ℕ→Finset J)
    (test : J→Query (Draws n)) (k t : ℕ) : Prop :=
  (∃w∈ws,w.stop=t ∧ w.stop∈y.donors ∧ max w.s w.cut≤k) ∨
    (∀ (i : ℕ), (k ≤ i) → (i < t) → ∃ q ∈ cuts i, (test q).hit (blank n) y ≠ 0)

lemma PagesOf.safe {n : ℕ} {J : Type*} {ws : List Entry} {y : Draws n} {sites : List Site}
    (b : PagesOf sites) (time : Timed 0 sites n) (cuts : ℕ→Finset J) (test : J→Query (Draws n))
    (mask : ∀w∈ws,w.stop∈y.donors → ∀i,w.active i → i∈y.mask)
    (cause : ∀f∈sites,∀k,b.rewind f.domain.stop=some k → coveredBy ws y cuts test k f.domain.stop)
    {i : ℕ} (donor : i∉y.mask) (zero : ∀q∈cuts i,(test q).hit (blank n) y=0) :
    ∀j<n,(birthEdit b.rewind j).preserves i j := by
  intro j hj
  cases e : b.rewind (j+1) with
  | none => simp [birthEdit,e,Edit.preserves]
  | some k =>
    obtain ⟨f,hf,eq⟩ := b.endAt time (by omega : 0<j+1) (by omega) e
    simp only [birthEdit,e,Edit.preserves]
    by_contra! bad
    obtain ⟨ji,ik⟩ := bad
    have hit := cause f hf k (eq ▸ e)
    rcases hit with ⟨w,hw,st,paid,ge⟩|alarm
    · exact donor (mask w hw paid i ⟨by omega,by omega,by omega⟩)
    · obtain ⟨q,hq,fails⟩ := alarm i ik (by omega)
      exact fails (zero q hq)

lemma birthFunding {a top : ℕ→ℝ} {n : ℕ} {A C : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} (big : 2^20≤A) (pos : ∀i,0<a i)
    (x : Exact a (fun i=>a i^2) top A T) (pay : T.Paid (1+A^330) (A^880)) :
    T.robust (A^880) (1+A^330) (A^848/24) := by
  refine ⟨pay,?_⟩
  intro w hw
  have el := eligible x w hw
  have p1 : 1≤A := by linarith only [big]
  have a32 := one_le_pow₀ p1 (n:=32)
  have pp := pow_pos (zero_lt_one.trans_le p1) 32
  have sp : 0<w.S a := Motif.roll_pos a pos w.s (Nat.sub_pos_of_lt el.before)
  have lift := (mul_le_mul_of_nonneg_right el.floor el.hp.le).trans el.hard
  have s32 := mul_le_mul_of_nonneg_right a32 sp.le
  have fac : A^880=A^32*A^848 := by ring
  rw [fac] at lift
  have bnd : A^32*(A^848*w.h) ≤ A^32*(3*w.S a) := by
    nlinarith only [s32,lift,el.small]
  linarith only [(le_of_mul_le_mul_left bnd pp)]

lemma physicalDuration {J : Type*} {a top : ℕ→ℝ} {n : ℕ} {A C : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} (np : 0<n) (big : 2^20≤A)
    (cap : C≤2^85*A^894) (x : Exact a (fun i=>a i^2) top A T)
    (pay : T.Paid (1+A^330) (A^880))
    (sep : T.disjoint) (pos : ∀i,0<a i) (under : ∀i,top i≤a i)
    (cuts : ℕ→Finset J) (test : J→Query (Draws n))
    (var : ∀i<n,∀q∈cuts i,∀e∈T.chronology,VarianceBound (test q).scale (test q).score
      (lottery a np e) ((test q).variance (lottery a np e)))
    (rare : ∀i<n,(∑q∈cuts i,(test q).cost (T.chronology.map (lottery a np)))≤
      A^3000*Real.exp (-(A^240)))
    (pages : Draws n→PagesOf T.sites)
    (cause : ∀y,Realized (T.chronology.map (lottery a np)) (blank n) y → ∀f∈T.sites,∀k,
      (pages y).rewind f.domain.stop=some k → coveredBy T.chronology y cuts test k f.domain.stop) :
    ∃y,Realized (T.chronology.map (lottery a np)) (blank n) y ∧
      (n:ℝ)/2≤((pages y).rows n:ℝ) := by
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using (physicalCalendar x).1
  have odds w (hw:w∈T.chronology) := (eligible x w hw).odds big pos under
  have ppos : 0<A := by linarith only [big]
  have fixed (w : Entry) (hw:w∈T.chronology) (s : Draws n) : (lottery a np w).chance s=w.p := by
    change clipped w.p=w.p
    rw [clipped,max_eq_right (odds w hw).1.le,min_eq_right (odds w hw).2.1]
  obtain ⟨y,run,keep⟩ := majorityDuration T big cap (fun i=>(pos i).le) (fun _=>rfl)
    (birthFunding big pos x pay) sep (fun w hw=>⟨(odds w hw).1.le,by
      have h := (le_div_iff₀ (pow_pos ppos 243)).mp (odds w hw).2.2.2.2.2
      linarith only [h]⟩)
    (blank n) (lottery a np) Draws.mask rfl fixed
    (fun w _ i s h=>(lotteryMask a np w s i h).1)
    (fun w _ i s h=>(lotteryMask a np w s i h).2) n
    (fun y=>birthClock (pages y).rewind) (fun y=>birthEdit (pages y).rewind)
    cuts test var rare (fun y _=>(pages y).correct time) (by
      intro y run i _ don free
      apply (pages y).safe time cuts test _ (cause y run) don free
      exact fun w hw=>((exactRegister np big x pay sep pos under run).1 w hw).2)
  have card := birthPhysical time (pages y).rewind (pages y).rows (pages y).openPage
    (pages y).keep (pages y).restore
  refine ⟨y,run,?_⟩
  calc
    (n:ℝ)/2 = (n:ℝ)*(1/2:ℝ) := by ring
    _ ≤ _ := keep
    _ ≤ _ := Nat.cast_le.mpr card

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

lemma Timed.siteBounds {s n : ℕ} {xs : List Site} (t : Timed s xs n) :
    s≤n ∧ ∀f∈xs,s≤f.beginning ∧ f.beginning<f.domain.stop ∧ f.domain.stop≤n := by
  induction t with
  | nil => simp
  | @cons b e u f fs start stop adv rest ih =>
    refine ⟨adv.le.trans ih.1,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|mem
    · omega
    have H := ih.2 g mem
    omega

lemma Timed.spaced {s n : ℕ} {xs : List Site} (t : Timed s xs n) :
    xs.Pairwise (fun f g=>f.domain.stop≤g.beginning) := by
  induction t with
  | nil => simp
  | cons _ stop _ r ih =>
    exact List.pairwise_cons.mpr ⟨fun g hg=>stop ▸ (r.siteBounds.2 g hg).1,ih⟩

lemma Timed.compareSites {s n : ℕ} {xs : List Site} (t : Timed s xs n) {f g : Site}
    (hf:f∈xs) (hg:g∈xs) :
    f=g ∨ f.domain.stop≤g.beginning ∨ g.domain.stop≤f.beginning := by
  induction t with
  | nil => simp at hf
  | cons start stop adv r ih =>
    rcases List.mem_cons.mp hf with rfl|ft <;> rcases List.mem_cons.mp hg with rfl|gt
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (stop ▸ (r.siteBounds.2 _ gt).1))
    · exact Or.inr (Or.inr (stop ▸ (r.siteBounds.2 _ ft).1))
    · exact ih ft gt

lemma Timed.atStop {s n : ℕ} {xs : List Site} (t : Timed s xs n) {f g : Site}
    (hf:f∈xs) (hg:g∈xs) (same:f.domain.stop=g.domain.stop) : f=g := by
  rcases t.compareSites hf hg with e|l|r
  · exact e
  · have := ((t.siteBounds.2 _ hg).2.1);omega
  · have := ((t.siteBounds.2 _ hf).2.1);omega

def decisionAt (xs : List Site) (action : Site→Option ℕ) (u : ℕ) : Option ℕ := by
  classical
  exact if h : ∃f∈xs,f.domain.stop=u then action h.choose else none

lemma Timed.decision {s n : ℕ} {xs : List Site} (t : Timed s xs n) (action : Site→Option ℕ)
    {f : Site} (hf:f∈xs) : decisionAt xs action f.domain.stop=action f := by
  classical
  have h : ∃g∈xs,g.domain.stop=f.domain.stop := ⟨f,hf,rfl⟩
  simp only [decisionAt,dite_eq_left h]
  rw [t.atStop h.choose_spec.1 hf h.choose_spec.2]

lemma Timed.openDecision {s n : ℕ} {xs : List Site} (t : Timed s xs n) (action : Site→Option ℕ)
    {f : Site} (hf:f∈xs) {j : ℕ} (a:f.beginning<j) (b:j<f.domain.stop) :
    decisionAt xs action j=none := by
  classical
  apply dite_eq_right
  rintro ⟨g,hg,eq⟩
  rcases t.compareSites hf hg with rfl|l|r
  · omega
  · have := (t.siteBounds.2 g hg).2.1;omega
  · omega

def PagesOf.fromActions {n : ℕ} {xs : List Site} (clock : Timed 0 xs n)
    (actions : Site→Option ℕ) (raw : ℕ→ℕ)
    (kept : ∀f∈xs, actions f=none → raw f.beginning+(f.domain.stop-f.beginning)≤raw f.domain.stop)
    (saved : ∀f∈xs,∀k,actions f=some k →
       boundary xs k ∧ k<f.domain.stop ∧ raw k≤raw f.domain.stop) : PagesOf xs where
  rewind := decisionAt xs actions
  rows := raw
  openPage := fun _ hf _ h1 h2=>clock.openDecision actions hf h1 h2
  keep := fun f hf e=>⟨(clock.siteBounds.2 _ hf).2.1,kept f hf ((clock.decision actions hf) ▸ e)⟩
  restore := fun f hf k e=>saved f hf k ((clock.decision actions hf) ▸ e)

lemma ownerSnapshot {n k : ℕ} {xs : List Site} (time : Timed 0 xs n) (hi:k≤n)
    (atoms : ∀f∈xs,f.kind=Kind.atom → ¬(f.beginning<k ∧ k<f.domain.stop)) : boundary xs k := by
  apply time.legal hi
  intro f hf
  cases eq : f.kind with
  | atom => exact atoms f hf eq
  | step =>
    simp only [Site.beginning,eq]
    omega
  | coin w =>
    simp only [Site.beginning,eq]
    omega

end
end LogisticRenewal.PilotLedger.Snapshot
