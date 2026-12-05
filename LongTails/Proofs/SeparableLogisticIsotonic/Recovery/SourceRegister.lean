import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceOrigin
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SavedResources

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def keyLive (tags : PriceTags) (b : ℝ) (r : Register) (k : ℕ×Block) :=
  Live tags b (k.1+1-k.2.tree.word.length) (k.1+1) (k.1+1) (r k.1 k.2).cell.tree.word

def tagged (a : ℕ→ℝ) (pos : ∀i,0<a i) (tags : PriceTags) (b : ℝ) (sites : List Site)
    (r : Register) (now : ℕ) := ∀t≤now,boundary sites t →
    ∀k∈stamped (stream a pos 0 [] t),keyLive tags b r k

lemma taggedZero (tags : PriceTags) (b : ℝ) (sites : List Site) (r : Register) :
    tagged a pos tags b sites r 0 := by
  intro t endT _
  have eq := Nat.eq_zero_of_le_zero endT
  simp [eq,stream,stamped]

lemma slotKey {X : Slot n a C} {L : List (Slot n a C)} (mem:X∈L) (m : measurable L) :
    (X.root.history.top.birth:ℕ)+1=X.right ∧ X.right-X.block.tree.word.length=X.left := by
  induction L with
  | nil => simp at mem
  | cons Y ys ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨m.2.2.2,by have e:=m.2.1;have f:=m.2.2.1;omega⟩
    · exact ih tail m.1

lemma stampedMember (X : Slot n a C) (L : List (Slot n a C)) (mem:X∈L) (m : measurable L) :
    ((X.root.history.top.birth:ℕ),X.block)∈stamped (bins L) := by
  rw [←stamps L m]
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

lemma keyToSlot (tags : PriceTags) (b : ℝ) (r : Register) {X : Slot n a C} {L : List (Slot n a C)}
    (mem:X∈L) (m : measurable L) :
    keyLive tags b r ((X.root.history.top.birth:ℕ),X.block) ↔
      Live tags b X.left X.right X.right (r (X.root.history.top.birth:ℕ) X.block).cell.tree.word := by
  obtain ⟨time,left⟩:=slotKey mem m
  simp only [keyLive,time,left]

lemma taggedAdvance {sites : List Site} {tags : PriceTags} {b : ℝ} (time : Timed 0 sites n)
    {f : Site} (mem:f∈sites) {L : List (Slot n a C)} (p : Page n a C pos f L) (r : Register)
    (v : Saved p.step.head.block) (old : Aligned pos f.beginning L) (m : measurable L)
    (ok : tagged a pos tags b sites r f.beginning)
    (paid : Live tags b p.step.head.left f.domain.stop f.domain.stop v.cell.tree.word) :
    tagged a pos tags b sites (r.write p.id p.step.head.block v) f.domain.stop := by
  intro t ht date k hk
  have inc := (time.siteBounds.2 f mem).2.1
  rcases ht.lt_or_eq with early|rfl
  · have before : t≤f.beginning := by
      by_contra! h
      rcases date with rfl|⟨g,hg,endg⟩
      · omega
      rcases time.compareSites mem hg with rfl|lt|gt
      · omega
      · have := (time.siteBounds.2 g hg).2.1;omega
      · omega
    have kid := stampedBound _ _ hk
    rw [sourceLength] at kid
    have prev:=ok t before date k hk
    unfold keyLive at prev ⊢
    rwa [r.previous _ _ _ _ _ (by have := p.time;omega)]
  · have aligned := p.aligned old
    have measured := p.measured old m
    rw [←aligned.nominal,←stamps _ measured] at hk
    obtain ⟨X,hX,rfl⟩:=List.mem_map.mp hk
    apply (keyToSlot _ _ _ hX measured).mpr
    rcases List.mem_cons.mp hX with rfl|tail
    · have birth : (p.step.head.root.history.top.birth:ℕ)=(p.id:ℕ) := by rw [p.step.ancestry];rfl
      rw [birth,r.written,p.step.interval.2,p.time]
      exact paid
    · have prior : X∈L := p.step.split ▸ List.mem_append_right _ tail
      have key := stampedMember X L prior m
      rw [old.nominal] at key
      have be := (slotKey prior m).1
      have behind := p.step.behind X tail
      rw [r.previous _ _ _ _ _ (by omega)]
      exact (keyToSlot _ _ _ prior m).mp
        (ok _ le_rfl (time.beginFence f mem) _ key)

lemma wordLive {tags : PriceTags} {b : ℝ} {l u t : ℕ} {X : Type*} (xs : List X) (physical : X→Block)
    (each : ∀x∈xs,Live tags b l u t (physical x).tree.word) :
    Live tags b l u t (word (xs.map physical)) := by
  induction xs with
  | nil => simp [word,Live]
  | cons x xs ih =>
    exact (ih (fun y mem=>each y (List.mem_cons_of_mem _ mem))).join (each _ List.mem_cons_self)

lemma tagSlots {tags : PriceTags} {b : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    {j now l u : ℕ} (past:j≤now) (date:boundary sites j) (ok : tagged a pos tags b sites r now)
    {L : List (Slot n a C)} (old : Aligned pos j L) (meas : measurable L)
    (part : List (Slot n a C)) (inside : ∀X∈part,X∈L ∧ l≤X.left ∧ X.right≤u) :
    Live tags b l u now (word (r.blocks part)) := by
  change Live tags b l u now (word ((r.rows part).map PilotFrontier.Frozen.Pair.actual))
  apply wordLive
  intro z hz
  obtain ⟨_,mem,rfl⟩:=List.mem_map.mp hz
  obtain ⟨X,hX,rfl⟩:=List.mem_map.mp mem
  obtain ⟨prior,left,right⟩:=inside X hX
  have key:=stampedMember X L prior meas
  rw [old.nominal] at key
  have paid:=(keyToSlot _ _ _ prior meas).mp (ok j past date _ key)
  exact paid.future bp left right ((old.seen _ prior).trans past)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Pair actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma stampedMass (bs : List Block) : ∀k∈stamped bs,k.2.tree.word.length≤k.1+1 := by
  induction bs with
  | nil => simp [stamped]
  | cons B bs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|mem
    · dsimp only
      have := blockHasRows B
      omega
    · exact ih _ mem

lemma tagSnapshot {tags : PriceTags} {b : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    {k now s m : ℕ} (endk : s+m=k) (past : k≤now) (date : boundary sites k)
    (ok : tagged a pos tags b sites r now)
    (cut : stream a pos 0 [] k=stream a pos s [] m++stream a pos 0 [] s) :
    Live tags b s k now (word (actuals (r.sectionRows a pos s m))) := by
  apply wordLive
  intro v hv
  obtain ⟨key,source,rfl⟩:=List.mem_map.mp hv
  obtain ⟨z,cell,rfl⟩:=List.mem_map.mp source
  let pair:ℕ×Block:=(s+z.1,z.2)
  have key : pair∈stamped (stream a pos 0 [] k) := by
    rw [cut,stampedAppend,sourceLength]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨z,cell,rfl⟩)
  have h:=ok k past date pair key
  have bound:=stampedBound _ _ cell
  rw [sourceLength] at bound
  have positive:=stampedMass _ _ cell
  apply h.future bp _ _ _
  all_goals dsimp only [pair];omega

lemma Page.goneInside (p : Page n a C pos f L) (old : Aligned pos f.beginning L)
    (X : Slot n a C) (inGone : X∈p.step.gone) : X∈L ∧ p.step.head.left≤X.left ∧ X.right≤f.beginning := by
  have prior : X∈L := p.step.split ▸ List.mem_append_left _ inGone
  have sep := List.pairwise_append.mp (p.step.split ▸ old.intervals)
  refine ⟨prior,?_,old.seen _ prior⟩
  rw [p.step.interval.1]
  exact cutBefore _ (fun B mem=>sep.2.2 X inGone B mem)

lemma PartitionAt.outerStart {p : Page n a C pos f L} (parts : PartitionAt p f.domain.s) :
    p.step.head.left≤f.domain.s := by
  have total : sourceCount (parts.older++p.step.rest)=f.domain.s := by
    rw [sourceCount,parts.scope,sourceLength]
  have m:=tailMeasure parts.older p.step.rest parts.measured
  rw [p.step.interval.1,←durationCut _ m,←total]
  change (word (bins p.step.rest)).length≤(word (bins (parts.older++p.step.rest))).length
  rw [show bins (parts.older++p.step.rest)=bins parts.older++bins p.step.rest from List.map_append,
    appendRows,List.length_append]
  exact Nat.le_add_right ..

lemma Page.oldTags {tags : PriceTags} {b : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L)
    (meas : measurable L) (date : boundary sites f.beginning) (ok : tagged a pos tags b sites r f.beginning) :
    Live tags b p.step.head.left f.beginning f.beginning (word (r.blocks parts.older)) ∧
    Live tags b f.domain.s f.beginning f.beginning (word (r.blocks parts.localRows)) := by
  constructor
  · apply tagSlots bp le_rfl date ok old meas
    intro X hx
    have member : X∈p.step.gone := parts.popped ▸ List.mem_append_right _ hx
    exact p.goneInside old _ member
  · apply tagSlots bp le_rfl date ok old meas
    intro X hx
    have member : X∈p.step.gone := parts.popped ▸ List.mem_append_left _ hx
    have h:=p.goneInside old _ member
    exact ⟨h.1,parts.includes X hx,h.2.2⟩

lemma Page.finishTags {tags : PriceTags} {b : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L)
    (meas : measurable L) (date : boundary sites f.beginning) (ok : tagged a pos tags b sites r f.beginning)
    {w core : List (ℝ×ℝ)} (wordEq : w=word (r.blocks parts.older)++core)
    (coreBound : Live tags b f.domain.s f.domain.stop f.domain.stop core) :
    Live tags b p.step.head.left f.domain.stop f.domain.stop w := by
  rw [wordEq]
  have lt := p.point.source.length_pos
  exact (((p.oldTags bp parts old meas date ok).1).future bp le_rfl (by omega) (by omega)).join
    (coreBound.future bp parts.outerStart le_rfl le_rfl)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

include pos in
lemma eligibleCharge (xs : List Site) (mem:f∈xs) (A : ℝ) (i s m : ℕ) {q h P : ℝ}
    (dom : f.domain=span s (m+1) q) (quiet : f.kind=Kind.step) (active : s ≤ i ∧ i < s+m)
    (sp : 0<roll a s m) (hp : 0<h) (qp : 0<q) (long : A^330*a (s+m)≤roll a s m)
    (due : q*h≤roll a s m+2*a (s+m)) (funds : 31*roll a s m/32≤P) :
    spent a A xs i (s+m)+demand (roll a s m) (2*a (s+m)) h q/P ≤ spent a A xs i (s+(m+1)) := by
  have rr:=expose sp (pos _) hp qp long due funds
  have edge : f.beginning=s+m := by simp [Site.beginning,quiet,dom,span]
  have stop : f.domain.stop=s+(m+1) := by rw [dom];rfl
  have pay := spendAt a (fun j=>(pos j).le) A i f mem (s:=s+m) (t:=s+(m+1)) (by omega) (by omega)
  have matchFee : siteFraction a A i f = exposure A (roll a s m) (a (s+m)) q := by
    simp [siteFraction,quiet,edge,dom,span,active]
  rw [matchFee] at pay
  exact (add_le_add_right rr _).trans pay

lemma Live.addFresh {tags : PriceTags} {b : ℝ} (bp : 0≤b) {lo hi : ℕ}
    {xs insert : List (ℝ×ℝ)} (old : Live tags b lo hi hi xs) (nonempty:lo<hi)
    (floor : ∀x∈insert,b≤x.1) : Live tags b lo hi hi (xs++insert) :=
  old.join (bornFloor tags bp lo hi hi nonempty insert floor)

lemma Page.unchangedLocal {tags : PriceTags} {b : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L)
    (meas : measurable L) (date : boundary sites f.beginning) (ok : tagged a pos tags b sites r f.beginning)
    (scope : f.domain.s≤f.beginning) (fresh : List (ℝ×ℝ)) (floor : ∀x∈fresh,b≤x.1) :
    Live tags b f.domain.s f.domain.stop f.domain.stop (word (r.blocks parts.localRows)++fresh) := by
  have inc := p.point.source.length_pos
  exact (((p.oldTags bp parts old meas date ok).2).future bp le_rfl (by omega) (by omega)).addFresh bp (by omega) floor

lemma Page.croppedLocal {tags : PriceTags} {b lam : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L)
    (meas : measurable L) (date : boundary sites f.beginning) (ok : tagged a pos tags b sites r f.beginning)
    (scope : f.domain.s≤f.beginning) (fresh : List (ℝ×ℝ)) (floor : ∀x∈fresh,b≤x.1)
    (lp:0≤lam) (lu:lam≤1)
    (spend : ∀ i, f.domain.s ≤ i → i < f.beginning →
      tags.cost i f.beginning+(1-lam)≤tags.cost i f.domain.stop) :
    Live tags b f.domain.s f.domain.stop f.domain.stop
      ((word (r.blocks parts.localRows)).map (fun x=>(lam*x.1,x.2))++fresh) := by
  have inc := p.point.source.length_pos
  have scaled := ((p.oldTags bp parts old meas date ok).2).crop bp lp lu spend
  exact (scaled.future bp le_rfl (by omega) le_rfl).addFresh bp (by omega) floor

lemma Page.savedLocal {tags : PriceTags} {b : ℝ} (bp : 0≤b) {sites : List Site} {r : Register}
    (p : Page n a C pos f L) (ok : tagged a pos tags b sites r f.beginning)
    (s m : ℕ) (start : f.domain.s=s) (prior : s+m≤f.beginning) (date : boundary sites (s+m))
    (cut : stream a pos 0 [] (s+m)=stream a pos s [] m++stream a pos 0 [] s)
    (fresh : List (ℝ×ℝ)) (floor:∀x∈fresh,b≤x.1) :
    Live tags b f.domain.s f.domain.stop f.domain.stop
      (word (actuals (r.sectionRows a pos s m))++fresh) := by
  have inc:=p.point.source.length_pos
  have back:=tagSnapshot bp rfl prior date ok cut
  rw [start]
  exact (back.future bp le_rfl (by omega) (by omega)).addFresh bp (by omega) floor

lemma taggedOutput {tags : PriceTags} {b : ℝ} (bp : 0≤b) {xs : List Site} {F : List (Slot n a C)}
    (r : Register) (time : Timed 0 xs n) (aligned : Aligned pos n F) (m : measurable F)
    (facts : tagged a pos tags b xs r n) :
    ∀x∈word (r.blocks F),(7/8)*b≤x.1 := by
  have all:=tagSlots bp le_rfl time.lastFence facts aligned m F
    (fun X h=>⟨h,Nat.zero_le X.left,aligned.seen X h⟩)
  exact all.amount bp

end
end LogisticRenewal.PilotLedger.Snapshot
