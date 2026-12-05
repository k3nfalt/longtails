import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.BirthDuration
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalRegistry

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (stream index pushAux)
noncomputable section

private lemma datedLeftovers (old : List Block) (B : Block) :
    ∃prefix0,old=prefix0++(pushAux old B).1 := by
  induction old generalizing B with
  | nil => exact ⟨[],rfl⟩
  | cons A L ih =>
    by_cases h : A.tree.height<B.tree.height
    · obtain ⟨front,eq⟩ := ih (glue A B h.le)
      exact ⟨A::front,by simp [pushAux,h,←eq]⟩
    · exact ⟨[],by simp [pushAux,h]⟩

lemma originSuffix (a : ℕ→ℝ) (pos : ∀i,0<a i) (s n : ℕ) (front back : List Block)
    (eq : stream a pos s [] n=front++back) : stream a pos s [] (word back).length=back := by
  induction n generalizing front back with
  | zero =>
    have emp : front=[] ∧ back=[] := List.append_eq_nil_iff.mp eq.symm
    rw [emp.2];rfl
  | succ n ih =>
    cases front with
    | nil =>
      simp only [List.nil_append] at eq
      subst back; rw [sourceLength]
    | cons B front =>
      obtain ⟨U,span⟩ := datedLeftovers (stream a pos s [] n) (PilotFrontier.Frozen.unitBlock (a (s+n)) (pos _))
      change _::(pushAux _ _).1=B::(front++back) at eq
      have rem := (List.cons.inj eq).2
      exact ih (U++front) back (by rw [span,rem,List.append_assoc])

def Register.dateRows (r : Register) (L : List Block) : ℕ :=
  ((stamped L).map (fun k=>(r k.1 k.2).cell.tree.word.length)).sum

def Register.rawAt (r : Register) (a : ℕ→ℝ) (pos : ∀i,0<a i) (j : ℕ) :=
  r.dateRows (stream a pos 0 [] j)

lemma blockHasRows (B : Block) : 0<B.tree.word.length := by
  by_contra! zero
  have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
  have total := (MixedPilot.recipeTotals B.tree).1
  rw [nil] at total
  exact B.mass_pos.ne' total.symm

lemma stampedBound (L : List Block) : ∀k∈stamped L,k.1<(word L).length := by
  induction L with
  | nil => simp [stamped]
  | cons B L ih =>
    intro k hk
    have positive := blockHasRows B
    change k∈(_,B)::stamped L at hk
    change _<(word L++B.tree.word).length
    rw [List.length_append]
    rcases List.mem_cons.mp hk with rfl|h
    · dsimp only;omega
    have past := ih _ h
    omega

lemma Register.pastDates (r : Register) (a : ℕ→ℝ) (pos : ∀i,0<a i) (j t : ℕ)
    (B : Block) (v : Saved B) (early : t≤j) : (r.write j B v).rawAt a pos t=r.rawAt a pos t := by
  unfold Register.rawAt Register.dateRows
  congr 1
  apply List.map_congr_left
  intro k mem
  have ear := stampedBound _ k mem
  rw [sourceLength] at ear
  rw [r.previous j B v _ _ (by omega)]

lemma Register.countRows {n : ℕ} {a : ℕ→ℝ} {C : ℝ} (r : Register) (L : List (Slot n a C))
    (ok : measurable L) :
    (word (PilotFrontier.Frozen.actuals (r.rows L))).length=r.dateRows (bins L) := by
  rw [Register.dateRows,←stamps L ok]
  unfold Register.rows PilotFrontier.Frozen.actuals
  generalize address L=slots
  induction slots with
  | nil => rfl
  | cons k xs ih =>
    simp only [List.map_cons,word,List.length_append,List.sum_cons,ih]
    exact Nat.add_comm ..

lemma Register.restoreRows {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}
    (r : Register) {j : ℕ} {L : List (Slot n a C)} (old : Aligned pos j L)
    (front back : List (Slot n a C)) (cut : L=front++back) (ok : measurable back) :
    r.rawAt a pos (sourceCount back)=(word (PilotFrontier.Frozen.actuals (r.rows back))).length := by
  rw [r.countRows back ok,Register.rawAt]
  have eq : stream a pos 0 [] j=bins front++bins back := by
    rw [←old.nominal,cut];simp [bins]
  rw [show sourceCount back=(word (bins back)).length from rfl,originSuffix a pos _ _ _ _ eq]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (Pair actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def Register.liveSize (r : Register) (L : List (Slot n a C)) :=
  (word (actuals (r.rows L))).length

lemma appendRows (u v : List Block) : word (u++v)=word v++word u := by
  induction u with
  | nil => simp [word]
  | cons B u ih => simp [word,ih,List.append_assoc]

lemma Register.sizeAppend (r : Register) (front back : List (Slot n a C)) :
    r.liveSize (front++back)=r.liveSize back+r.liveSize front := by
  simp only [Register.liveSize,Register.append,actuals,List.map_append,appendRows,List.length_append]

lemma Register.readDate (r : Register) {L : List (Slot n a C)} {j : ℕ} (old : Aligned pos j L)
    (ok : measurable L) : r.rawAt a pos j=r.liveSize L := by
  rw [Register.liveSize,r.countRows _ ok,Register.rawAt,←old.nominal]

lemma Register.writeSize (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (ok : measurable L) (v : Saved p.step.head.block) :
    (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop=
      r.liveSize p.step.rest+v.cell.tree.word.length := by
  rw [(r.write p.id p.step.head.block v).readDate (p.aligned old) (p.measured old ok)]
  have safe (X : Slot n a C) (mem : X∈p.step.rest) : (X.root.history.top.birth:ℕ)<(p.id:ℕ) := by
    have ord := p.step.behind X mem
    have m := tailMeasure p.step.gone p.step.rest (p.step.split ▸ ok)
    have get (Y : List (Slot n a C)) (m : measurable Y) : ∀B∈Y,(B.root.history.top.birth:ℕ)+1=B.right := by
      induction Y with
      | nil => simp
      | cons Q Y ih =>
        intro B h
        rcases List.mem_cons.mp h with rfl|h
        · exact m.2.2.2
        · exact ih m.1 _ h
    have := get _ m X mem
    omega
  have id : (p.step.head.root.history.top.birth:ℕ)=(p.id:ℕ) := by rw [p.step.ancestry]; rfl
  change (word (actuals (((r.write p.id p.step.head.block v).pair
      p.step.head.root.history.top.birth p.step.head.block)::
        (r.write p.id p.step.head.block v).rows p.step.rest))).length=_
  rw [r.older _ _ _ _ safe,id]
  change (word (actuals (r.rows p.step.rest))++
      ((r.write p.id p.step.head.block v) p.id p.step.head.block).cell.tree.word).length=_
  rw [r.written,List.length_append]
  rfl

lemma Register.stepSize (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (ok : measurable L) (v : Saved p.step.head.block)
    (cost : r.liveSize p.step.gone+(f.domain.stop-f.beginning)≤v.cell.tree.word.length) :
    r.rawAt a pos f.beginning+(f.domain.stop-f.beginning)≤
      (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop := by
  rw [r.writeSize p old ok,r.readDate old ok,congrArg r.liveSize p.step.split,r.sizeAppend]
  omega

lemma Register.restoreSize (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (ok : measurable L) (v : Saved p.step.head.block) :
    r.rawAt a pos p.step.head.left≤(r.write p.id p.step.head.block v).rawAt a pos f.domain.stop := by
  have tail := tailMeasure p.step.gone p.step.rest (p.step.split ▸ ok)
  rw [p.step.interval.1,←durationCut _ tail,r.restoreRows old _ _ p.step.split tail,r.writeSize p old ok]
  exact Nat.le_add_right ..

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma Register.partialSize (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (ok : measurable L) (v : Saved p.step.head.block)
    (saved : List (Slot n a C)) {k : ℕ} (original : bins (saved++p.step.rest)=PilotFrontier.Frozen.stream a pos 0 [] k)
    (meas : measurable (saved++p.step.rest)) (amount : r.liveSize saved≤v.cell.tree.word.length) :
    r.rawAt a pos k≤(r.write p.id p.step.head.block v).rawAt a pos f.domain.stop := by
  have read : r.rawAt a pos k=r.liveSize (saved++p.step.rest) := by
    rw [Register.rawAt,←original,Register.liveSize,r.countRows _ meas]
  rw [read,r.sizeAppend,r.writeSize p old ok]
  omega

lemma Page.rollbackDate {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    {all : List Site} (legal : ∀X∈L,boundary all X.right) (old : measurable L) :
    boundary all p.step.head.left := by
  rw [p.step.interval.1]
  let b := p.step.rest
  have meas : measurable b := tailMeasure p.step.gone p.step.rest (p.step.split ▸ old)
  have owned : ∀X∈b,boundary all X.right := by
    intro X hx
    exact legal X (p.step.split ▸ List.mem_append_right _ hx)
  change boundary all (cut b)
  cases eq : b with
  | nil => exact Or.inl rfl
  | cons Z next =>
    rw [eq] at meas owned
    have on := owned Z (List.mem_cons_self ..)
    have atEdge : cut (Z::next)=Z.right := by
      rw [←durationCut _ meas]
      change (word (bins next)++Z.block.tree.word).length=_
      rw [List.length_append]
      exact meas.2.2.1.symm
    rwa [atEdge]

structure Receipt (all : List Site) (act : Site→Option ℕ) {f : Site} {L : List (Slot n a C)}
    (p : Page n a C pos f L) (r : Register) (v : Saved p.step.head.block) : Prop where
  minted : act f=none → r.liveSize p.step.gone+(f.domain.stop-f.beginning)≤v.cell.tree.word.length
  saved : ∀k,act f=some k → boundary all k ∧ k<f.domain.stop ∧
    r.rawAt a pos k≤(r.write p.id p.step.head.block v).rawAt a pos f.domain.stop

inductive Deposit (all : List Site) (act : Site→Option ℕ) :
    {L F : List (Slot n a C)} → {xs : List Site} → Plan pos L xs F→Register→Register→Prop
  | done (L : List (Slot n a C)) (r : Register) : Deposit all act (.done L) r r
  | more {L F : List (Slot n a C)} {f xs} {r t : Register}
      {p : Page n a C pos f L} {tail : Plan pos p.after xs F}
      (v : Saved p.step.head.block) (stamp : Receipt all act p r v)
      (rest : Deposit all act tail (r.write p.id p.step.head.block v) t) :
      Deposit all act (.more p tail) r t

lemma Deposit.past {all xs : List Site} {act : Site→Option ℕ} {L F : List (Slot n a C)}
    {P : Plan pos L xs F} {r t : Register} (run : Deposit all act P r t) {s u : ℕ}
    (time : Timed s xs u) {i : ℕ} (early : i≤s) : t.rawAt a pos i=r.rawAt a pos i := by
  induction run generalizing s u with
  | done => rfl
  | @more _ _ f xs r t p tail v _ rest ih =>
    cases time with
    | cons start stop lt clock =>
      rw [ih clock (by omega)]
      exact r.pastDates a pos _ _ _ _ (by have := p.time;omega)

lemma Deposit.receipts {all xs : List Site} {act : Site→Option ℕ} {L F : List (Slot n a C)}
    {P : Plan pos L xs F} {r t : Register} (run : Deposit all act P r t) {s u : ℕ}
    (time : Timed s xs u) (old : Aligned pos s L) (ok : measurable L) :
    ∀f∈xs,(act f=none → t.rawAt a pos f.beginning+(f.domain.stop-f.beginning)≤t.rawAt a pos f.domain.stop) ∧
      (∀k,act f=some k → boundary all k ∧ k<f.domain.stop ∧ t.rawAt a pos k≤t.rawAt a pos f.domain.stop) := by
  induction run generalizing s u with
  | done => simp
  | @more _ _ f xs r t p tail v receipt rest ih =>
    cases time with
    | cons start stop adv clock =>
      intro g mem
      rcases List.mem_cons.mp mem with rfl|mem
      · have here := start ▸ old
        have endSame := rest.past clock (i:=g.domain.stop) (by omega)
        have earlier (i) (hi : i<g.domain.stop) : t.rawAt a pos i=r.rawAt a pos i := by
          rw [rest.past clock (i:=i) (by omega)]
          exact r.pastDates a pos _ _ _ _ (by have := p.time;omega)
        constructor
        · intro none
          rw [earlier _ (by omega),endSame]
          exact r.stepSize p here ok v (receipt.minted none)
        · intro k hit
          obtain ⟨good,gt,h⟩ := receipt.saved k hit
          exact ⟨good,gt,by rw [earlier k gt,endSame];exact h⟩
      · exact ih clock (stop ▸ p.aligned (start ▸ old)) (p.measured (start ▸ old) ok) g mem

def Deposit.pages {xs : List Site} {act : Site→Option ℕ} {L F : List (Slot n a C)}
    {P : Plan pos L xs F} {r t : Register} (run : Deposit xs act P r t) {u : ℕ}
    (time : Timed 0 xs u) (old : Aligned pos 0 L) (ok : measurable L) : PagesOf xs :=
  PagesOf.fromActions time act (t.rawAt a pos) (fun f hf=>(run.receipts time old ok f hf).1)
    (fun f hf=>(run.receipts time old ok f hf).2)

end
end LogisticRenewal.PilotLedger.Snapshot
