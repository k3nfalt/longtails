import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalDraws
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalResources

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Scope LastGuards stream pushAux index sealsLocal hardLift)
noncomputable section

inductive Kind where
  | atom
  | step
  | coin (entry : Entry)

structure Site where
  domain : Snapshot.Span
  kind : Kind

def Site.beginning (s : Site) :=
  match s.kind with
  | .atom => s.domain.s
  | _ => s.domain.stop-1

def Layout.sites {a e : ℕ → ℝ} {v : Snapshot.Span} : Layout a e v → List Site
  | .leaf w => [⟨w,.atom⟩]
  | .divide _ _ _ l r => l.sites++r.sites
  | @Layout.quiet _ _ w _ _ t => t.sites++[⟨w,.step⟩]
  | .risky w _ t => t.sites++[⟨w.toSpan,.coin w⟩]

inductive Timed : ℕ → List Site → ℕ → Prop
  | nil (s : ℕ) : Timed s [] s
  | cons {s t u : ℕ} {f : Site} {L : List Site} (first : f.beginning=s)
      (last : f.domain.stop=t) (advances : s<t) (rest : Timed t L u) : Timed s (f::L) u

lemma Timed.thenDo {s t u : ℕ} {L R : List Site} (first : Timed s L t) (rest : Timed t R u) :
    Timed s (L++R) u := by
  induction first with
  | nil => exact rest
  | cons a b d _ ih => exact .cons a b d (ih rest)

lemma Timed.one {s t : ℕ} (f : Site) (first : f.beginning=s) (last : f.domain.stop=t) (lt : s<t) :
    Timed s [f] t := .cons first last lt (.nil _)

inductive ValidSite (a top : ℕ → ℝ) (A : ℝ) : Site → Prop
  | single (s q) : ValidSite a top A ⟨span s 1 q,.atom⟩
  | low {s m h q} (data : AtLast a (fun i=>a i^2) s m q h) (cheap : q<A^880) :
      ValidSite a top A ⟨span s (m+1) q,.atom⟩
  | quiet {s m h q} (data : AtLast a (fun i=>a i^2) s m q h) (high : A^880≤q)
      (out : ¬marked a A s m) : ValidSite a top A ⟨span s (m+1) q,.step⟩
  | risk {s m h q cut ideal} (data : AtLast a (fun i=>a i^2) s m q h) (high : A^880≤q)
      (active : marked a A s m) :
      ValidSite a top A ⟨span s (m+1) q,
        .coin ⟨span s (m+1) q,cut,ideal,hazard (roll a s m) (a (s+m)) q h (top (s+m)),h⟩⟩

lemma physicalCalendar {a top : ℕ → ℝ} {A : ℝ} {v : Snapshot.Span} {T : Layout a (fun i=>a i^2) v}
    (x : Exact a (fun i=>a i^2) top A T) :
    Timed v.s T.sites v.stop ∧ ∀f∈T.sites,ValidSite a top A f := by
  induction x with
  | single s q =>
    refine ⟨Timed.one _ rfl rfl (by dsimp [span];omega),?_⟩
    intro f h;obtain rfl := List.mem_singleton.mp h;exact ValidSite.single ..
  | low data cheap =>
    refine ⟨Timed.one _ rfl rfl (by dsimp [span];omega),?_⟩
    intro f h;obtain rfl := List.mem_singleton.mp h;exact .low data cheap
  | split kp lp _ _ _ _ _ il ir =>
    refine ⟨?_,?_⟩
    · have r := il.1.thenDo ir.1
      simpa only [Layout.sites,span,Nat.add_assoc] using r
    · intro f h;rcases List.mem_append.mp h with hl|hr
      · exact il.2 f hl
      · exact ir.2 f hr
  | quiet data high out _ ih =>
    refine ⟨ih.1.thenDo (Timed.one _ (by dsimp [Site.beginning,span]) rfl (by dsimp [span];omega)),?_⟩
    intro f h;rcases List.mem_append.mp h with sub|mem
    · exact ih.2 f sub
    · obtain rfl := List.mem_singleton.mp mem;exact .quiet data high out
  | choice data high active _ _ ih =>
    refine ⟨ih.1.thenDo (Timed.one _ (by dsimp [Site.beginning,span]) rfl (by dsimp [span];omega)),?_⟩
    intro f h;rcases List.mem_append.mp h with sub|mem
    · exact ih.2 f sub
    · obtain rfl := List.mem_singleton.mp mem;exact .risk data high active

lemma sideConditions {a e : ℕ → ℝ} {v : Snapshot.Span} (T : Layout a e v) (P : Snapshot.Span→Prop)
    (ok : T.allSites P) : ∀f∈T.sites,P f.domain := by
  induction T with
  | leaf => intro f h;obtain rfl := List.mem_singleton.mp h;exact ok
  | divide _ _ _ _ _ il ir =>
    intro f h;rcases List.mem_append.mp h with l|r;exact il ok.1 f l;exact ir ok.2 f r
  | quiet _ _ ih =>
    intro f h;rcases List.mem_append.mp h with l|r;exact ih ok.1 f l
    obtain rfl := List.mem_singleton.mp r;exact ok.2
  | risky _ _ _ ih =>
    intro f h;rcases List.mem_append.mp h with l|r;exact ih ok.1 f l
    obtain rfl := List.mem_singleton.mp r;exact ok.2

lemma AtLast.full {a : ℕ → ℝ} (pos : ∀i,0<a i) {s m : ℕ} {q h D : ℝ}
    (g : AtLast a (fun i=>a i^2) s m q h) (src : tests a (fun i=>a i^2) s (m+1) (q-D))
    (db : 16≤D) :
    h*roll a s (m+1)<roll (fun i=>a i^2) s (m+1) := by
  let S := roll a s m
  let E := roll (fun i=>a i^2) s m
  let z := a (s+m)
  have sb : 0<S := roll_pos a pos s g.nonempty
  have eb : 0<E := roll_pos _ (fun i=>sq_pos_of_pos (pos i)) s g.nonempty
  have sh := (div_le_iff₀ g.positive).mp (old_room _ _ s m g.positive src (g.prior m le_rfl))
  have price := src m (Nat.lt_succ_self _) (fun _=>S/E) (fun _=>div_pos sb eb) monotone_const
  rw [test_const a (fun i=>a i^2) s m (S/E)] at price
  have eq : S/E*E=S := div_mul_cancel₀ _ eb.ne'
  have square : S^2≤(q-D)*E := by
    change 2*(S/E)*S-(S/E)^2*E≤q-D at price
    nlinarith only [mul_le_mul_of_nonneg_right price eb.le,congrArg (fun x:ℝ=>x^2) eq,congrArg (fun x:ℝ=>x*S) eq]
  have pressure := g.hard.le
  have ahead : D*h≤2*z := by change S≤(q-D)*h at sh;change q*h≤S+2*z at pressure;nlinarith only [pressure,sh]
  have lifted := hardLift sb (pos _) g.positive square eb.le pressure ahead db
  simpa only [S,E,z,roll,Finset.sum_range_succ] using lifted

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Scope LastGuards stream pushAux index sealsLocal hardLift)
noncomputable section

def nominal (a : ℕ → ℝ) (pos : ∀i,0<a i) (s t : ℕ) :=
  (pushAux (stream a pos s [] (t-1-s)) (PilotFrontier.Frozen.unitBlock (a (t-1)) (pos _))).2

structure Atomic (a : ℕ → ℝ) (pos : ∀i,0<a i) (s t : ℕ) (B : Block) : Prop where
  source : Segment a (fun i=>a i^2) s (t-s) B
  layout : stream a pos 0 [] t=index (stream a pos 0 [] s) B
  last : B.tree.height≤a (t-1)

lemma singleAtom (a : ℕ → ℝ) (pos : ∀i,0<a i) (s : ℕ) :
    Atomic a pos s (s+1) (nominal a pos s (s+1)) := by
  have eq : nominal a pos s (s+1)=PilotFrontier.Frozen.unitBlock (a s) (pos s) := by simp [nominal,stream,pushAux]
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.add_sub_cancel_left] using PilotFrontier.Frozen.unitSegment a pos s
  · simp only [stream,Nat.zero_add]
  · simpa only [Nat.add_sub_cancel] using (PilotFrontier.Frozen.unitHeight (pos s)).le

lemma fullAtom {a : ℕ → ℝ} (pos : ∀i,0<a i) {s m : ℕ} {q h C D : ℝ}
    (g : AtLast a (fun i=>a i^2) s m q h) (r : Ready a pos C D (span s (m+1) q))
    (debit : 16≤D) :
    Atomic a pos s (s+(m+1)) (nominal a pos s (s+(m+1))) := by
  let t := s+(m+1)
  let B := PilotFrontier.Frozen.unitBlock (a (s+m)) (pos _)
  let L := stream a pos s [] m
  let Z := (pushAux L B).2
  obtain ⟨_,src,scope,guard⟩ := r
  simp only [span,Nat.add_sub_cancel_left] at src scope guard
  have jump := g.full pos src debit
  obtain ⟨empty,mass,energy⟩ := sealsLocal a pos s m g.prior jump
  change (pushAux L B).1=[] at empty
  change Z.tree.mass=_ at mass
  change Z.tree.energy=_ at energy
  have prev := scope.prefix (Nat.lt_succ_self m)
  have endp : t-1=s+m := by dsimp only [t];omega
  have len : t-s=m+1 := by dsimp only [t];omega
  have eq : nominal a pos s t=Z := by simp only [nominal,t,Nat.add_succ_sub_one,Nat.add_sub_cancel_left,L,B,Z]
  change Atomic a pos s t _
  rw [eq]
  have line : h≤Z.tree.height := by
    rw [Z.attained,le_div_iff₀ Z.mass_pos,mass,energy];exact jump.le
  refine ⟨⟨by omega,len.symm ▸ mass,len.symm ▸ energy,?_⟩,?_,?_⟩
  · intro j lim
    by_cases proper : j≤m
    · exact (g.prior j proper).trans (mul_le_mul_of_nonneg_right line
        (Finset.sum_nonneg fun i _=>(pos _).le))
    · have right : j=m+1 := by omega
      rw [right,←mass,←energy,Z.attained,div_mul_cancel₀ _ Z.mass_pos.ne']
  · simp only [t,stream,Nat.zero_add]
    change index (stream a pos 0 [] (s+m)) B=index (stream a pos 0 [] s) Z
    rw [prev]
    have split := PilotFrontier.Frozen.joinExterior L (stream a pos 0 [] s) B empty
    change (pushAux (L++_) B).2::(pushAux (L++_) B).1=_
    rw [split];rfl
  · rw [endp]
    have rate := (PilotFrontier.Frozen.pushStructure L B (PilotFrontier.Frozen.streamSpan a pos s m).2).2.1
    exact rate.trans (PilotFrontier.Frozen.unitHeight (pos (s+m))).le

lemma ValidSite.atom {a top : ℕ → ℝ} {A C D : ℝ} {f : Site} {pos : ∀i,0<a i}
    (v : ValidSite a top A f) (r : Ready a pos C D f.domain) (dp : 16≤D) :
    Atomic a pos f.beginning f.domain.stop (nominal a pos f.beginning f.domain.stop) := by
  cases v with
  | single s q => exact singleAtom a pos s
  | low data _ => exact fullAtom pos data r dp
  | @quiet s m h q _ _ _ =>
    simpa only [Site.beginning,span,Nat.add_succ_sub_one,Nat.add_assoc] using singleAtom a pos (s+m)
  | @risk s m h q cut ideal _ _ _ =>
    simpa only [Site.beginning,span,Nat.add_succ_sub_one,Nat.add_assoc] using singleAtom a pos (s+m)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (stream index pushAux pushStructure streamSpan)

noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ}

structure Slot (n : ℕ) (a : ℕ → ℝ) (C : ℝ) where
  block : Block
  root : Frozen.StackRoot (fun i : Fin n=>i.val) (fun i=>a i) C
  m : block.tree.mass=root.moment.mass
  h : block.tree.height=root.moment.height

def Slot.left (X : Slot n a C) := X.root.history.top.left
def Slot.right (X : Slot n a C) := X.root.history.top.right
def bins (L : List (Slot n a C)) := L.map Slot.block

def cut : List (Slot n a C) → ℕ
  | [] => 0
  | X::L => max X.right (cut L)

lemma cutBefore (L : List (Slot n a C)) {s : ℕ} (bound : ∀X∈L,X.right≤s) : cut L≤s := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons X L ih => exact max_le (bound _ (List.mem_cons_self ..)) (ih (fun Y h=>bound _ (List.mem_cons_of_mem _ h)))

lemma beforeCut (L : List (Slot n a C)) : ∀X∈L,X.right≤cut L := by
  induction L with
  | nil => simp
  | cons A L ih =>
    intro X h;rcases List.mem_cons.mp h with rfl|w
    · exact le_max_left ..
    · exact (ih _ w).trans (le_max_right ..)

def separated (L : List (Slot n a C)) := L.Pairwise (fun x y=>y.right≤x.left)

lemma sumGet {α : Type*} (L : List α) (f : α→ℝ) : ∑i : Fin L.length,f (L.get i)=(L.map f).sum := by
  have v : (List.ofFn (fun i:Fin L.length=>f (L.get i)))=L.map f := by
    change List.ofFn (f ∘ L.get)=_
    rw [←List.map_ofFn];simp
  rw [←v,List.sum_ofFn]

structure PoolResult (L : List (Slot n a C)) (B : Block) (birth : Fin n) (τ : ℝ) where
  gone : List (Slot n a C)
  rest : List (Slot n a C)
  split : L=gone++rest
  popped : bins rest=(pushAux (bins L) B).1
  head : Slot n a C
  nominal : head.block=(pushAux (bins L) B).2
  weight : head.root.moment.weight=Frozen.pay birth (Frozen.mix
    (fun i:Fin gone.length=>(gone.get i).root.moment)
    (Frozen.factor (fun i:Fin gone.length=>(gone.get i).root.moment) τ head.block.tree.height))
  interval : head.left=cut rest ∧ head.right=(birth:ℕ)+1
  sep : separated (head::rest)
  behind : ∀X∈rest,X.right≤(birth:ℕ)
  ancestry : head.root.history=.close
    ⟨birth,cut rest,(birth:ℕ)+1,head.block.tree.mass⟩ gone.length (fun i=>(gone.get i).root.history)

lemma nominalPop (L : List (Slot n a C)) (B : Block) (birth : Fin n) (τ : ℝ)
    (orderedBins : ordered (bins L)) (sep : separated L)
    (past : ∀X∈L,X.right≤(birth:ℕ))
    (cp : 0<C) (b1 : 1≤B.tree.mass) (cap : (pushAux (bins L) B).2.rent≤C)
    (raw : (a birth)^2≤B.tree.energy)
    (rise : B.tree.height≤τ) (pulse : B.tree.height≤B.tree.mass) :
    Nonempty (PoolResult L B birth τ) := by
  let Z := (pushAux (bins L) B).2
  obtain ⟨_,smaller,gone0,split,under,m,e⟩ := pushStructure (bins L) B orderedBins
  obtain ⟨gone,rest,parts,rel,popped⟩ := List.map_eq_append_iff.mp split
  change bins gone=gone0 at rel
  change bins rest=(pushAux (bins L) B).1 at popped
  rw [←rel] at under m e
  let kid (i : Fin gone.length) := (gone.get i).root
  let I : Frozen.Interval (Fin n) := ⟨birth,cut rest,(birth:ℕ)+1,Z.tree.mass⟩
  have ranges := List.pairwise_append.mp (parts ▸ sep)
  have mem (i : Fin gone.length) : gone.get i∈gone := List.get_mem ..
  have goneMem (i : Fin gone.length) : gone.get i∈L := parts ▸ List.mem_append_left _ (mem i)
  have done (i : Fin gone.length) : (kid i).history.top.right≤(birth:ℕ) := past _ (goneMem i)
  have up (i : Fin gone.length) : (kid i).moment.height≤Z.tree.height := by
    change (gone.get i).root.moment.height≤_
    rw [←(gone.get i).h]
    exact under _ (List.mem_map.mpr ⟨_,mem i,rfl⟩)
  have mass : (∑i,(kid i).moment.mass)+B.tree.mass=Z.tree.mass := by
    have prep : (∑i,(kid i).moment.mass)=(bins gone|>.map (fun X=>X.tree.mass)).sum := by
      simp only [kid,←Slot.m,bins,List.map_map,Function.comp_def]
      exact sumGet gone (fun X=>X.block.tree.mass)
    rw [prep,m];ring
  have energy : (∑i,(kid i).moment.mass*(kid i).moment.height)+B.tree.mass*B.tree.height=
      Z.tree.mass*Z.tree.height := by
    have prep : (∑i,(kid i).moment.mass*(kid i).moment.height)=(bins gone|>.map (fun X=>X.tree.energy)).sum := by
      simp only [kid,←Slot.m,←Slot.h,bins,List.map_map,Function.comp_def]
      simp_rw [PilotFrontier.Frozen.heightWork,mul_comm (Slot.block _).tree.height]
      exact sumGet gone (fun X=>X.block.tree.mass*X.block.tree.height)
    rw [prep,←mul_comm B.tree.height,←PilotFrontier.Frozen.heightWork,←mul_comm Z.tree.height,←PilotFrontier.Frozen.heightWork,e];ring
  have massOne : 1≤Z.tree.mass := by
    have nn := Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(kid i).valid.mass_pos.le)
    linarith only [nn,mass,b1]
  have left (i : Fin gone.length) : cut rest≤(kid i).history.top.left := cutBefore rest
    (fun X hX=>ranges.2.2 _ (mem i) _ hX)
  have early : cut rest≤(birth:ℕ) := cutBefore rest (fun X hx=>past _ (parts ▸ List.mem_append_right _ hx))
  have distinct (i j : Fin gone.length) (ne : i≠j) :
      (kid i).history.top.right≤(kid j).history.top.left ∨ (kid j).history.top.right≤(kid i).history.top.left := by
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact Or.inr (List.pairwise_iff_getElem.mp ranges.1 i j i.isLt j.isLt ij)
    · exact Or.inl (List.pairwise_iff_getElem.mp ranges.1 j i j.isLt i.isLt ji)
  have price : Z.tree.mass/Z.tree.height≤C := Z.width ▸ cap
  let R := Frozen.StackRoot.construct kid birth I rise cp rfl early (Nat.lt_succ_self _) massOne Z.height_pos
    B.mass_pos.le smaller pulse price mass energy
    (by rw [mul_comm,←PilotFrontier.Frozen.heightWork];exact raw)
    up left done distinct
  let head : Slot n a C := ⟨Z,R,rfl,rfl⟩
  refine ⟨⟨gone,rest,parts,popped,head,rfl,rfl,⟨rfl,rfl⟩,?_,
    (fun X hx=>past _ (parts ▸ List.mem_append_right _ hx)),rfl⟩⟩
  exact List.pairwise_cons.mpr ⟨fun X hx=>beforeCut rest X hx,ranges.2.1⟩

end
end LogisticRenewal.PilotLedger.Snapshot
