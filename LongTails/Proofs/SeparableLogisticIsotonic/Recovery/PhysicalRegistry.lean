import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalPlan
import LongTails.Proofs.SeparableLogisticIsotonic.PilotPhysicalCrop
import LongTails.Proofs.SeparableLogisticIsotonic.PilotPhysicalSnapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif (tests)
open PilotFrontier
open PilotFrontier.Frozen (stream index pushAux)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma wholePlan {A D : ℝ} (np : 0<n) (big : 2^20≤A) (dp : 16≤D) (amp : ∀i,1≤a i)
    (cp : 0<C) (src : tests a (fun i=>a i^2) 0 n (C-D)) :
    ∃ T : Layout a (fun i=>a i^2) (span 0 n C), ∃F : List (Slot n a C), ∃P : Plan pos [] T.sites F,
      Exact a (fun i=>a i^2) (PilotFrontier.Frozen.stateHeight a pos) A T ∧
      T.Paid (1+A^330) (A^880) ∧ T.disjoint ∧ Aligned pos n F ∧
      (∀j,∀w∈P.tests j, (∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C) := by
  obtain ⟨T,x,pay,sep,range⟩ := checkedWhole a pos np big src
  obtain ⟨clock,valid⟩ := physicalCalendar x
  have original := sideConditions T _ range
  have before : @Aligned n a C pos 0 [] := ⟨rfl,by simp,by simp [separated]⟩
  have prices := allPrices pos np (by linarith only [dp]:1≤D) src
  have timed : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using clock
  obtain ⟨F,⟨P⟩,after⟩ := timed.assemble pos (fun f hf=>⟨valid f hf,original f hf⟩) dp cp amp prices le_rfl before
  exact ⟨T,F,P,x,pay,sep,after,P.safeMaps timed before prices⟩

lemma pushWord (L : List Block) (B : Block) : word (index L B)=word L++B.tree.word := by
  induction L generalizing B with
  | nil => simp [index,pushAux,word]
  | cons A L ih =>
    by_cases rise : A.tree.height<B.tree.height
    · have eq : index (A::L) B=index L (glue A B rise.le) := by simp [index,pushAux,rise]
      rw [eq,ih];change word L++(A.tree.word++B.tree.word)=(word L++A.tree.word)++B.tree.word
      exact (List.append_assoc ..).symm
    · simp [index,pushAux,rise,word]

lemma pushWord' (L : List Block) (B : Block) :
    word (pushAux L B).1++(pushAux L B).2.tree.word=word L++B.tree.word := pushWord L B

lemma sourceLength (s m : ℕ) : (word (stream a pos s [] m)).length=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (word (index _ _)).length=m+1
    rw [pushWord,List.length_append,ih]
    rfl

lemma globalLength {s t : ℕ} {B : Block} (h : Atomic a pos s t B) : B.tree.word.length=t-s := by
  have len := congrArg (fun x:List Block=>(word x).length) h.layout
  change (word (stream a pos 0 [] t)).length=(word (index (stream a pos 0 [] s) B)).length at len
  rw [pushWord,List.length_append,sourceLength,sourceLength] at len
  omega

def sourceCount (L : List (Slot n a C)) := (word (bins L)).length

def measurable : List (Slot n a C) → Prop
  | [] => True
  | X::L => measurable L ∧ X.left=sourceCount L ∧ X.right=sourceCount L+X.block.tree.word.length ∧
      (X.root.history.top.birth:ℕ)+1=X.right

lemma durationCut (L : List (Slot n a C)) (ok : measurable L) : sourceCount L=cut L := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    change (word (bins L)++X.block.tree.word).length=max X.right (cut L)
    rw [List.length_append,←ih ok.1,show (word (bins L)).length=sourceCount L from rfl,←ok.2.2.1]
    exact (max_eq_left (ok.2.2.1 ▸ Nat.le_add_right ..)).symm

lemma Page.measured {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (old : Aligned pos f.beginning L) (meas : measurable L) : measurable p.after := by
  let g := p.step
  have tailProper (head back : List (Slot n a C)) (rule : measurable (head++back)) : measurable back := by
    induction head with
    | nil => exact rule
    | cons A head ih => exact ih rule.1
  have rest := tailProper g.gone g.rest (g.split ▸ meas)
  have cut := durationCut g.rest rest
  have sized : sourceCount p.after=f.domain.stop := by
    change (word (bins p.after)).length=_
    rw [(p.aligned old).nominal,sourceLength]
  change (word (bins g.rest)++g.head.block.tree.word).length=_ at sized
  rw [List.length_append] at sized
  change sourceCount g.rest+g.head.block.tree.word.length=f.domain.stop at sized
  refine ⟨rest,g.interval.1.trans cut.symm,g.interval.2.trans (p.time.trans sized.symm),?_⟩
  rw [g.ancestry]
  exact g.interval.2.symm

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (Pair)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i}

def address (L : List (Slot n a C)) :=
  L.map (fun X=>((X.root.history.top.birth:ℕ),X.block))

def stamped : List Block → List (ℕ×Block)
  | [] => []
  | B::L => ((word L).length+B.tree.word.length-1,B)::stamped L

lemma stamps (L : List (Slot n a C)) (m : measurable L) : address L=stamped (bins L) := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    change ((X.root.history.top.birth:ℕ),X.block)::address L=
      (sourceCount L+X.block.tree.word.length-1,X.block)::stamped (bins L)
    rw [ih m.1,←m.2.2.1,←m.2.2.2,Nat.add_sub_cancel]

structure Saved (B : Block) where
  cell : Block
  calibrated : cell.tree.height=B.tree.height
  marks : List ℕ
  length : marks.length≤cell.tree.word.length

def Register := (j : ℕ) → (B : Block) → Saved B

def Register.pair (r : Register) (j : ℕ) (B : Block) : Pair :=
  ⟨B,(r j B).cell,(r j B).calibrated⟩
def Register.rows (r : Register) (L : List (Slot n a C)) : List Pair :=
  (address L).map (fun p=>r.pair p.1 p.2)

def Register.write (r : Register) (j : ℕ) (B : Block) (v : Saved B) : Register :=
  fun k T=>by classical exact if k=j then (if c : B=T then c ▸ v else r k T) else r k T

lemma Register.written (r : Register) (j : ℕ) (B : Block) (v : Saved B) :
    r.write j B v j B=v := by classical simp [Register.write]

lemma Register.previous (r : Register) (j : ℕ) (B : Block) (v : Saved B) (k : ℕ) (T : Block)
    (early : k<j) : r.write j B v k T=r k T := by
  classical simp [Register.write,Nat.ne_of_lt early]

lemma Register.older (r : Register) (j : ℕ) (B : Block) (v : Saved B) (L : List (Slot n a C))
    (early : ∀X∈L,(X.root.history.top.birth:ℕ)<j) : (r.write j B v).rows L=r.rows L := by
  unfold Register.rows
  apply List.map_congr_left
  intro x hx
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
  change (r.write j B v).pair (X.root.history.top.birth:ℕ) X.block=_
  unfold Register.pair
  simp only [r.previous _ _ _ _ _ (early X hX)]

lemma Register.recover (r : Register) (A B : List (Slot n a C)) (am : measurable A) (bm : measurable B)
    (eq : bins A=bins B) : r.rows A=r.rows B := by rw [Register.rows,Register.rows,stamps A am,stamps B bm,eq]

lemma Register.original (r : Register) (L : List (Slot n a C)) : PilotFrontier.Frozen.originals (r.rows L)=bins L := by
  simp [Register.rows,address,Register.pair,PilotFrontier.Frozen.originals,bins,List.map_map,Function.comp_def]

lemma Register.append (r : Register) (L K : List (Slot n a C)) : r.rows (L++K)=r.rows L++r.rows K := by
  simp [Register.rows,address]

lemma tailMeasure (head rest : List (Slot n a C)) (paid : measurable (head++rest)) : measurable rest := by
  induction head with
  | nil => exact paid
  | cons X head ih => exact ih paid.1

lemma originalCut (L : List (Slot n a C)) {s m : ℕ} (old : Aligned pos (s+m) L)
    (meas : measurable L)
    (eq : PilotFrontier.Frozen.stream a pos 0 [] (s+m)=
      PilotFrontier.Frozen.stream a pos s [] m++PilotFrontier.Frozen.stream a pos 0 [] s) :
    ∃localRows ext,L=localRows++ext ∧ bins localRows=PilotFrontier.Frozen.stream a pos s [] m ∧
      bins ext=PilotFrontier.Frozen.stream a pos 0 [] s ∧
      (∀X∈localRows,s≤X.left) ∧ (∀X∈ext,X.left<s) ∧ measurable ext := by
  obtain ⟨ls,ext,split,inside,outside⟩ := List.map_eq_append_iff.mp (old.nominal.trans eq)
  change bins ls=_ at inside
  change bins ext=_ at outside
  have endp : sourceCount ext=s := by rw [sourceCount,outside,sourceLength]
  have good := split ▸ meas
  have base := tailMeasure ls ext good
  have first (front : List (Slot n a C)) (ok : measurable (front++ext)) :
      ∀X∈front,s≤X.left := by
    induction front with
    | nil => simp
    | cons B fs ih =>
      intro X hx
      rcases List.mem_cons.mp hx with rfl|later
      · have start := ok.2.1
        change X.left=sourceCount (fs++ext) at start
        rw [start,←endp]
        have words (left right : List Block) : word (left++right)=word right++word left := by
          induction left with
          | nil => simp [word]
          | cons B left ih => simp only [List.cons_append,word,ih,List.append_assoc]
        simp [sourceCount,bins,words]
      · exact ih ok.1 _ later
  have last (l : List (Slot n a C)) (ok : measurable l) :
      ∀X∈l,X.left<sourceCount l := by
    induction l with
    | nil => simp
    | cons B l ih =>
      intro X hx
      have inc : 0<B.block.tree.word.length := by
        by_contra! zero
        have nil : B.block.tree.word=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp zero)
        have z := (MixedPilot.recipeTotals B.block.tree).1
        rw [nil] at z
        change 0=B.block.tree.mass at z
        exact B.block.mass_pos.ne' z.symm
      have sum : sourceCount (B::l)=sourceCount l+B.block.tree.word.length := List.length_append
      rw [sum]
      rcases List.mem_cons.mp hx with rfl|later
      · rw [ok.2.1];omega
      · exact (ih ok.1 _ later).trans_le (Nat.le_add_right ..)
  exact ⟨ls,ext,split,inside,outside,first ls good,endp ▸ last ext base,base⟩

end
end LogisticRenewal.PilotLedger.Snapshot
