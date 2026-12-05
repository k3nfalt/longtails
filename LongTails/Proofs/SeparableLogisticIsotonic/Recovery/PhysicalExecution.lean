import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RegisteredSelection
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ClippedEdges
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RestoredEdges

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier RawHardware
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def LocalWork (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    (tags : PriceTags) (K : ℝ) (time : ℕ) (sites : List Site)
    (cause : ℕ→ℕ→Prop) (core : List (ℝ×ℝ)) :=
  Finished tags a K f.domain.s f.domain.stop core ∧
  ((r.liveSize parts.localRows+(f.domain.stop-f.beginning)≤core.length ∧
    core.length≤r.liveSize parts.localRows+time*(f.domain.stop-f.beginning)) ∨
    (∃k,boundary sites k ∧ k≤f.beginning ∧ cause k f.domain.stop ∧
       r.rawAt a pos k≤r.rawAt a pos f.domain.s+core.length ∧
       r.rawAt a pos f.domain.s+core.length≤r.rawAt a pos k+time*(f.domain.stop-k)))

structure EditReceipt (p : Page n a C pos f L) (r : Register) (v : Saved p.step.head.block)
    (tags : PriceTags) (K : ℝ) (time : ℕ) (sites : List Site) (cause : ℕ→ℕ→Prop)
    (choice : Option ℕ) : Prop where
  finished : Finished tags a K p.step.head.left f.domain.stop v.cell.tree.word
  receipt : Receipt sites (fun _=>choice) p r v
  charged : ∃k,boundary sites k ∧ k≤f.beginning ∧
    (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop≤r.rawAt a pos k+time*(f.domain.stop-k)
  causeIf : ∀k,choice=some k → cause k f.domain.stop
  radii : Radii v.cell.tree.word

lemma Page.work (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {tags : PriceTags} {K : ℝ} {time : ℕ} {sites : List Site} {cause : ℕ→ℕ→Prop}
    (old : Aligned pos f.beginning L) (meas : measurable L) (date : boundary sites f.beginning)
    (hardware : HardwareAt a pos tags K sites r f.beginning) (kn : 1≤K) (rise : ∀i,a (i+1)≤K*a i)
    (v : Saved p.step.head.block) (core : List (ℝ×ℝ)) (wordEq : v.cell.tree.word=word (r.blocks parts.older)++core)
    (valid : f.domain.s<f.domain.stop)
    (normal : LocalWork p parts r tags K time sites cause core) (radii : Radii v.cell.tree.word) :
    ∃choice,EditReceipt p r v tags K time sites cause choice := by
  have full : Finished tags a K p.step.head.left f.domain.stop v.cell.tree.word := by
    refine ⟨p.joinEdge kn rise parts old meas date hardware.2 wordEq valid normal.1.1,?_⟩
    exact p.finishTags (div_nonneg (width kn).1.le (by norm_num)) parts old meas date hardware.1 wordEq normal.1.2
  have rows : v.cell.tree.word.length=r.liveSize parts.older+core.length := by rw [wordEq,List.length_append];rfl
  rcases normal.2 with ⟨lo,hi⟩|⟨k,legal,early,lost,rew,ret⟩
  · have fee : v.cell.tree.word.length≤r.liveSize p.step.gone+time*(f.domain.stop-f.beginning) := by
      rw [parts.popped,r.sizeAppend,rows];omega
    refine ⟨none,full,⟨?_,?_⟩,⟨f.beginning,date,le_rfl,relativeClock p old meas r v time fee⟩,?_,radii⟩
    · intro _
      rw [parts.popped,r.sizeAppend,rows];omega
    · intro _ bad;cases bad
    · intro _ bad;cases bad
  · have count : (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop=r.rawAt a pos f.domain.s+core.length := by
      rw [r.writeSize p old meas v,r.partStart p parts,rows,Nat.add_assoc]
    have live := p.point.source.length_pos
    refine ⟨some k,full,⟨?_,?_⟩,⟨k,legal,early,count ▸ ret⟩,?_,radii⟩
    · intro bad;cases bad
    · intro l eq;cases eq;exact ⟨legal,by omega,count ▸ rew⟩
    · intro l eq;cases eq;exact lost

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

structure RecordState (all : List Site) (tags : PriceTags) (K bias d U : ℝ) (book : Fin n→ℝ)
    (r : Register) (j : ℕ) (L : List (Slot n a C)) : Prop where
  historical : Archived r a pos (boundary all) j d U
  order : Aligned pos j L
  stamps : measurable L
  keys : ∀X∈L,boundary all X.right
  widths : sound r L
  read : obeys r L book bias
  real : HardwareAt a pos tags K all r j
  radii : RadiiAt a pos all r j

lemma Timed.excludes {xs : List Site} {f : Site} (time : Timed 0 xs n) (mem : f∈xs)
    {k : ℕ} (legal : boundary xs k) (later : f.beginning<k) : f.domain.stop≤k := by
  rcases legal with zero|⟨g,h,eq⟩
  · omega
  · rcases time.compareSites mem h with rfl|after|before
    · omega
    · have := (time.siteBounds.2 g h).2.1;omega
    · omega

lemma Timed.startLegal {xs : List Site} {f : Site} (time : Timed 0 xs n) (mem : f∈xs) :
    boundary xs f.beginning := time.beginFence f mem

lemma RecordState.advance {xs : List Site} {tags : PriceTags} {K bias d U : ℝ} {book : Fin n→ℝ}
    {r : Register} {L : List (Slot n a C)} {f : Site} {p : Page n a C pos f L}
    {v : Saved p.step.head.block} (time : Timed 0 xs n) (mem : f∈xs)
    (s : RecordState (pos:=pos) xs tags K bias d U book r f.beginning L)
    (saved : Stored p r book bias d U v)
    (output : Finished tags a K p.step.head.left f.domain.stop v.cell.tree.word) (rad : Radii v.cell.tree.word) :
    RecordState (pos:=pos) xs tags K bias d U book (r.write p.id p.step.head.block v) f.domain.stop p.after := by
  let newR := r.write p.id p.step.head.block v
  have aligned := p.aligned s.order
  have m := p.measured s.order s.stamps
  have live := (time.siteBounds.2 f mem).2.1
  have ends := p.time
  have date := newR.dateIs aligned m
  have journal := r.makeArchive (a:=a) (pos:=pos) p.step.head.block v (boundary xs)
    (by omega : f.beginning≤(p.id:ℕ)) ends s.historical (fun k legal later=>time.excludes mem legal later) (date ▸ saved.2.2)
  refine ⟨journal,aligned,m,?_,saved.2.1,saved.1,⟨?_,?_⟩,Radii.write time mem p v s.order s.stamps s.radii rad⟩
  · intro X hx
    rcases List.mem_cons.mp hx with rfl|prior
    · exact Or.inr ⟨f,mem,(p.step.interval.2.trans p.time).symm⟩
    · exact s.keys X (p.step.split ▸ List.mem_append_right _ prior)
  · exact taggedAdvance time mem p r v s.order s.stamps s.real.origin output.2
  · exact datedAdvance time mem p r v s.order s.stamps s.real.edges output.1

lemma Receipt.replaceAct {all : List Site} {a₁ a₂ : Site→Option ℕ} {f : Site} {L : List (Slot n a C)}
    {p : Page n a C pos f L} {r : Register} {v : Saved p.step.head.block}
    (ok : Receipt all a₁ p r v) (eq : a₂ f=a₁ f) : Receipt all a₂ p r v :=
  ⟨fun h=>ok.minted (eq ▸ h),fun k h=>ok.saved k (eq ▸ h)⟩

lemma Deposit.setAction {all xs : List Site} {a₁ a₂ : Site→Option ℕ} {L F : List (Slot n a C)}
    {P : Plan pos L xs F} {r t : Register} (run : Deposit all a₁ P r t)
    (same : ∀f∈xs,a₂ f=a₁ f) : Deposit all a₂ P r t := by
  induction run with
  | done => exact .done ..
  | more v stamp _ more =>
    exact .more v (stamp.replaceAct (same _ (List.mem_cons_self ..)))
      (more (fun f hf=>same _ (List.mem_cons_of_mem _ hf)))

lemma journey {all xs : List Site} {L F : List (Slot n a C)} {tags : PriceTags}
    {K bias d U : ℝ} {rate s t : ℕ} {book : Fin n→ℝ} {r : Register}
    (P : Plan pos L xs F) (full : Timed 0 all n) (clock : Timed s xs t) (part : ∀f∈xs,f∈all)
    (tests : ℕ→Finset (Fin n→ℝ)) (placed : AllLocated tests P) (cause : ℕ→ℕ→Prop)
    (start : RecordState (pos:=pos) all tags K bias d U book r s L)
    (produce : ∀{f : Site} {l : List (Slot n a C)},f∈all → (p : Page n a C pos f l) → Located tests p →
      ∀R : Register,RecordState (pos:=pos) all tags K bias d U book R f.beginning l →
      ∃v : Saved p.step.head.block,∃act,Stored p R book bias d U v ∧ EditReceipt p R v tags K rate all cause act) :
    ∃stop : Register,∃action : Site→Option ℕ, Deposit all action P r stop ∧
      (∀f∈xs,∀k,action f=some k → cause k f.domain.stop) ∧
      Meter all rate P r stop ∧ RawJournal all tags (seed K/3) P r stop ∧
      RecordState (pos:=pos) all tags K bias d U book stop t F := by
  classical
  induction P generalizing s r with
  | done =>
    cases clock
    exact ⟨_,fun _=>none,.done ..,by simp,.done ..,.done ..,start⟩
  | @more L F f fs p tail ih =>
    cases clock with
    | cons fst last adv rest =>
      have mem := part f (List.mem_cons_self ..)
      have old := fst ▸ start
      obtain ⟨v,act,stored,ticket⟩ := produce mem p placed.1 r old
      have after := old.advance full mem stored ticket.finished ticket.radii
      obtain ⟨stop,action,ledger,causes,meter,raw,finish⟩ := ih rest (fun g hg=>part g (List.mem_cons_of_mem _ hg)) placed.2 (by rw [←last];exact after)
      let ac (g : Site) := if g.domain.stop=f.domain.stop then act else action g
      have kept (g : Site) (mem : g∈fs) : ac g=action g := by
        have facts := rest.siteBounds.2 g mem
        exact ite_eq_right (by omega)
      have atHead : ac f=act := ite_eq_left rfl
      refine ⟨stop,ac,.more v (ticket.receipt.replaceAct atHead) (ledger.setAction kept),?_,
        .more v ticket.charged meter,.more v (fun _ _ _=>ticket.finished.2) raw,finish⟩
      intro g hg k given
      rcases List.mem_cons.mp hg with rfl|m
      · exact ticket.causeIf k (atHead ▸ given)
      · exact causes g m k (kept g m ▸ given)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C A R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

structure PhysicalSettings (a : ℕ→ℝ) (n : ℕ) (A C R : ℝ) where
  K : ℝ
  jumps : ℕ
  ticks : ℕ
  whole : Sizes
  split : Sizes
  amp : ∀i,1≤a i
  big : 2^110≤A
  low : A^880≤C
  maxCost : C≤2^85*A^894
  range : 1≤K ∧ C≤K ∧ R≤K
  sourceRise : 0≤R ∧ ∀i,a (i+1)≤R*a i
  free : roll a 0 n≤seed K*((2:ℝ)^(jumps+1)-1)
  engine : LowLocal.Engine a (A^880) (lowFee A) whole
  group : ∀s m q,0<m → 0≤q → q≤A^880 → tests a (LowLocal.eOne a) s (m+1) q →
    Nonempty (Prepared a (LowLocal.eOne a) s m (q+lowFee A) split)
  shape : ∀b∈[whole,split],(1/K≤b.base ∧ b.ratio≤K ∧ 0<b.ratio ∧ b.jump≤K)
  duration : max whole.steps split.steps+jumps+2≤ticks

lemma shapeConfig {a : ℕ→ℝ} {n : ℕ} (amp : ∀i,1≤a i) {R A C U : ℝ} {V : ℕ}
    (big : 2^110≤A) (lo : A^880≤C) (cc : C≤2^85*A^894) (rp : 0≤R)
    (rise : ∀i,a (i+1)≤R*a i) (upper : ∀i,2*a i≤U) (scale : U≤(2:ℝ)^V)
    (np : 0<n) :
    ∃cfg : PhysicalSettings a n A C R,cfg.K=sizeBudget C R ∧
      (cfg.ticks:ℝ)≤V+4*A^11+12+2*Real.log (max 512 (2*roll a 0 n/seed cfg.K)) := by
  have ap : 1≤A := by linarith only [big]
  have mild : 2^20≤A := by linarith only [big]
  have pp (i) : 0<a i := zero_lt_one.trans_le (amp i)
  have raw (i) : 1/2≤a i := by linarith only [amp i]
  obtain ⟨x,whole,x0,x1,x2,steps⟩ := LowLocal.deploy mild scale rp a pp raw upper rise
  obtain ⟨y,split,y0,y1,y2,work⟩ := LowLocal.deployForests mild scale rp a pp raw upper rise
  let K := sizeBudget C R
  have power := broad ap lo rp
  obtain ⟨J,grant,jcap⟩ := lengthRoom power.1 (roll_pos _ pp 0 np)
  have hn := pow_pos (zero_lt_one.trans_le ap) 66
  have bound : 1/K≤1/(204800*A^66) := one_div_le_one_div_of_le (by positivity) power.2.2.2.1
  have hp : 0<2*(A^880+2) := by positivity
  let ticks := max x.steps y.steps+J+2
  refine ⟨⟨K,J,ticks,x,y,amp,big,lo,cc,⟨power.1,power.2.1,power.2.2.1⟩,⟨rp,rise⟩,grant,whole,split,?_,le_rfl⟩,rfl,?_⟩
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact ⟨bound.trans x0,x1 ▸ power.2.2.2.2.1,x1 ▸ hp,x2.trans power.2.2.2.2.2⟩
    · exact ⟨bound.trans y0,y1 ▸ power.2.2.2.2.1,y1 ▸ hp,y2.trans power.2.2.2.2.2⟩
  · change ((max x.steps y.steps+J+2:ℕ):ℝ)≤_
    push_cast
    linarith only [max_le steps work,jcap]

lemma PhysicalSettings.riseK (v : PhysicalSettings a n A C R) (i : ℕ) : a (i+1)≤v.K*a i :=
  (v.sourceRise.2 i).trans (mul_le_mul_of_nonneg_right v.range.2.2 (zero_le_one.trans (v.amp i)))

def baseRegister : Register := fun _ cell=>savedBlock cell rfl

lemma baseState (sites : List Site) (tags : PriceTags) {K bias d U : ℝ} (dp : 0≤d) (book : Fin n→ℝ) :
    RecordState (a:=a) (pos:=pos) (C:=C) sites tags K bias d U book baseRegister 0 [] := by
  refine ⟨?_,⟨rfl,by simp,by simp [separated]⟩,trivial,by simp,by simp [sound],by simp [obeys],HardwareAt.initial ..,Radii.atZero a pos sites baseRegister⟩
  intro k zero _
  obtain rfl := Nat.eq_zero_of_le_zero zero
  exact ⟨trivial,dp,by intro _ hx;cases hx⟩

end
end LogisticRenewal.PilotLedger.Snapshot
