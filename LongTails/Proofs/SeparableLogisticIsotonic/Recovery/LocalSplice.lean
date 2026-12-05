import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalResponse

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Pair pushAux index stream splitPop)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

structure PartitionAt (p : Page n a C pos f L) (s : ℕ) where
  localRows : List (Slot n a C)
  older : List (Slot n a C)
  popped : p.step.gone=localRows++older
  scope : bins (older++p.step.rest)=stream a pos 0 [] s
  inner : bins localRows=stream a pos s [] (f.beginning-s)
  includes : ∀X∈localRows,s≤X.left
  outside : ∀X∈older++p.step.rest,X.left<s
  measured : measurable (older++p.step.rest)

lemma smartSplit {B L₁ L₂ : List (Slot n a C)} (same : B=L₁++L₂) {r k : List (Slot n a C)}
    (eq : B=r++k) (short : L₁.length≤r.length) :
    ∃out,r=L₁++out ∧ L₂=out++k := by
  have both := same.symm.trans eq
  let out := r.drop L₁.length
  have frontEq : r.take L₁.length=L₁ := by
    have a := congrArg (List.take L₁.length) both
    simpa [List.take_append_of_le_length,short] using a.symm
  have split : r=L₁++out := by
    calc r=r.take L₁.length++r.drop L₁.length := (List.take_append_drop ..).symm
         _=L₁++out := congrArg (·++out) frontEq
  rw [split,List.append_assoc] at both
  exact ⟨out,split,List.append_cancel_left both⟩

lemma wholeParts {D : ℝ} (p : Page n a C pos f L) (source : Aligned pos f.beginning L)
    (m : measurable L) (ready : Ready a pos C D f.domain)
    (live : f.domain.s≤f.beginning) (away : f.beginning<f.domain.stop)
    (collapse : (pushAux (stream a pos f.domain.s [] (f.beginning-f.domain.s)) p.atom).1=[]) :
    Nonempty (PartitionAt p f.domain.s) := by
  let s := f.domain.s
  let j := f.beginning-s
  have time : s+j=f.beginning := Nat.add_sub_of_le live
  have past : j<f.domain.stop-s := by dsimp only [j,s];omega
  have scopeEq := ready.range.prefix past
  obtain ⟨localRows,ext,total,inside,outside,inc,exc,meas⟩ := originalCut L
    (Eq.mpr (congrArg (fun v=>Aligned pos v L) time) source) m scopeEq
  have global : pushAux (bins L) p.atom=
      pushAux (bins ext) (pushAux (bins localRows) p.atom).2 := by
    have proof := PilotFrontier.Frozen.joinExterior (bins localRows) (bins ext) p.atom (inside ▸ collapse)
    have raw := congrArg bins total
    rw [show bins (localRows++ext)=bins localRows++bins ext from List.map_append] at raw
    rw [raw];exact proof
  have restLen : p.step.rest.length≤ext.length := by
    have po := p.step.popped
    change bins p.step.rest=(pushAux (bins L) p.atom).1 at po
    rw [global] at po
    have ord : ordered (bins ext) := outside ▸ (PilotFrontier.Frozen.streamSpan a pos 0 s).2
    obtain ⟨_,_,g,cut,_,_,_⟩ := PilotFrontier.Frozen.pushStructure _ (pushAux (bins localRows) p.atom).2 ord
    have len := congrArg List.length cut
    rw [←po] at len
    simp only [bins,List.length_map,List.length_append] at len
    omega
  have lenA := congrArg List.length total
  have lenB := congrArg List.length p.step.split
  simp only [List.length_append] at lenA lenB
  obtain ⟨old,cut,rest⟩ := smartSplit total p.step.split (by omega)
  exact ⟨⟨localRows,old,cut,rest ▸ outside,inside,inc,rest ▸ exc,rest ▸ meas⟩⟩

lemma partitionLeaf (p : Page n a C pos f L) (source : Aligned pos f.beginning L)
    (meas : measurable L) (eq : f.domain.s=f.beginning) :
    Nonempty (PartitionAt p f.domain.s) := by
  have free : ∀X∈L,X.left<f.beginning := by
    intro X hx
    have one : X.root.history.top.left<X.root.history.top.right := by
      have mem : X.root.history.top.left≤(X.root.history.top.birth:ℕ) ∧
          (X.root.history.top.birth:ℕ)<X.root.history.top.right :=
        X.root.support _ (X.root.own ▸ one_ne_zero)
      omega
    exact one.trans_le (source.seen _ hx)
  refine ⟨⟨[],p.step.gone,rfl,?_,?_,by simp,?_,?_⟩⟩
  · calc bins (p.step.gone++p.step.rest)=bins L := congrArg bins p.step.split.symm
         _ = stream a pos 0 [] f.domain.s := by rw [eq,source.nominal]
  · simp [eq,bins,stream]
  · rw [eq];exact Eq.mp (congrArg (fun l=>∀X∈l,X.left<f.beginning) p.step.split) free
  · exact p.step.split ▸ meas

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Pair collateral crossed transfer reserve signedSpace capped actuals originals deltaMass)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def Register.blocks (r : Register) (l : List (Slot n a C)) := actuals (r.rows l)
def Register.delta (r : Register) (l : List (Slot n a C)) := deltaMass (r.rows l)

lemma Register.parts (r : Register) (l k : List (Slot n a C)) :
    r.blocks (l++k)=r.blocks l++r.blocks k ∧ r.delta (l++k)=r.delta l+r.delta k := by
  simp [Register.blocks,Register.delta,Register.append,actuals,deltaMass]

lemma crossedTail (left right : List Pair) {M E : ℝ} (pop : crossed (left++right) M E) :
    crossed right (M+blockMass (originals left)) (E+blockEnergy (originals left)) := by
  induction left generalizing M E with
  | nil => simpa [originals,blockMass,blockEnergy] using pop
  | cons B l ih =>
    change crossed right (M+(B.original.tree.mass+blockMass (originals l)))
      (E+(B.original.tree.energy+blockEnergy (originals l)))
    rw [←add_assoc,←add_assoc]
    exact ih pop.2

lemma Page.cross (p : Page n a C pos f L) (r : Register) :
    crossed (r.rows p.step.gone) p.atom.tree.mass p.atom.tree.energy := by
  obtain ⟨lost,kept,layout,cut,trav⟩ := PilotFrontier.Frozen.splitPop (r.rows L) p.atom
  have keptLen : kept.length=(r.rows p.step.rest).length := by
    rw [r.original] at cut
    have len := congrArg List.length (cut.trans p.step.popped.symm)
    simpa only [originals,List.length_map,Register.rows,address,bins] using len
  have dup := congrArg r.rows p.step.split
  rw [r.append] at dup
  have sizes := congrArg List.length (layout.symm.trans dup)
  simp only [List.length_append] at sizes
  have len : lost.length=(r.rows p.step.gone).length := by omega
  have take := congrArg (List.take lost.length) (layout.symm.trans dup)
  rw [List.take_left,len,List.take_left] at take
  exact take ▸ trav

lemma PartitionAt.numbers {p : Page n a C pos f L} (cut : PartitionAt p f.domain.s)
    (le : f.domain.s≤f.beginning) (ends : f.beginning≤f.domain.stop) :
    blockMass (bins cut.localRows)+p.atom.tree.mass=roll a f.domain.s (f.domain.stop-f.domain.s) ∧
    blockEnergy (bins cut.localRows)+p.atom.tree.energy=roll (fun i=>a i^2) f.domain.s (f.domain.stop-f.domain.s) := by
  have action := p.point.source
  have start := (PilotFrontier.Frozen.streamSpan a pos f.domain.s (f.beginning-f.domain.s)).1.totals
  unfold Page.atom
  rw [cut.inner,start.1,start.2,action.mass,action.energy]
  have len : f.domain.stop-f.domain.s=(f.beginning-f.domain.s)+(f.domain.stop-f.beginning) := by omega
  rw [len,roll_add,roll_add,Nat.add_sub_of_le le];exact ⟨rfl,rfl⟩

structure Offer (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register) (u U : ℝ) where
  core : Block
  mass : core.tree.mass=blockMass (r.blocks parts.localRows)+p.atom.tree.mass+u
  energy : core.tree.energy=blockEnergy (r.blocks parts.localRows)+p.atom.tree.energy+
      transfer (r.rows p.step.gone) p.height+p.height*u
  fee : rent (r.blocks (parts.older++p.step.rest))+core.tree.fee≤U

lemma Page.spliced (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {D d U u : ℝ} (ord : ordered (bins L)) (bal : p.Balance)
    (ready : Ready a pos C D f.domain) (scope : f.domain.s≤f.beginning)
    (cap : capped (r.rows L) d) (money : C+d≤U) (old : funded (r.blocks L) U)
    (add : u≤a (f.domain.stop-1)) (gift : Offer p parts r u U) :
    ∃ G : Block,G.tree.height=p.height ∧ G.tree.word=word (r.blocks parts.older)++gift.core.tree.word ∧
      G.tree.mass=p.step.head.block.tree.mass+(r.delta p.step.gone+u) ∧
      funded (G::r.blocks p.step.rest) U := by
  let g := p.step.gone
  let b := p.atom
  let left := parts.localRows
  let outer := parts.older
  let tail := p.step.rest
  have lsplit : L=left++(outer++tail) := p.step.split.trans (by rw [parts.popped,List.append_assoc])
  have sizes := parts.numbers scope (by have := p.point.source.length_pos;omega)
  have npos := ready.positive
  let stop := f.domain.stop
  let s := f.domain.s
  have len : s+(stop-s-1)=stop-1 := by dsimp [s,stop];omega
  have len' : stop-s-1+1=stop-s := by dsimp [s,stop];omega
  have raw := ready.prices (stop-s-1) (by dsimp [s,stop];omega)
  change collateral (PilotFrontier.Frozen.stream a pos 0 [] s) (roll a s _) (roll _ s _) (a (s+_)) C at raw
  rw [len,len',←sizes.1,←sizes.2,←parts.scope] at raw
  have pop := p.cross r
  rw [parts.popped,r.append] at pop
  have crossed := crossedTail _ _ pop
  rw [r.original] at crossed
  have localSplit : r.rows L=r.rows left++r.rows (outer++tail) :=
    (congrArg r.rows lsplit).trans (r.append ..)
  have signed := PilotFrontier.Frozen.signedFromAngles (r.rows (outer++tail)) (r.rows left)
    (localSplit ▸ (r.original L ▸ ord)) (fun H hp=>localSplit ▸ PilotFrontier.Frozen.capAngles (r.rows L) hp cap (r.original L ▸ ord))
  have oldSplit : r.blocks L=r.blocks left++r.blocks (outer++tail) :=
    (congrArg r.blocks lsplit).trans (r.parts ..).1
  have paid (i k : List Block) (yes : funded (i++k) U) : funded k U := by
    induction i with
    | nil => exact yes
    | cons A k ih => exact ih yes.1
  have remaining := paid _ _ (oldSplit ▸ old)
  have hm : 0<stop-s := by dsimp [s,stop];omega
  have fullMass : 0<blockMass (bins left)+b.tree.mass :=
    sizes.1 ▸ roll_pos _ pos s hm
  have rootM := bal.volume
  have rootE := bal.energy
  have sm : (∑i,(rootList g i).mass)=blockMass (bins g) := by
    simp only [rootList,←Slot.m,blockMass,bins,List.map_map,Function.comp_def];exact sumGet g (fun x=>x.block.tree.mass)
  have se : (∑i,(rootList g i).mass*(rootList g i).height)=blockEnergy (bins g) := by
    simp only [rootList,←Slot.m,←Slot.h,blockEnergy,bins,List.map_map,Function.comp_def]
    simp_rw [mul_comm (Slot.block _).tree.mass,←PilotFrontier.Frozen.heightWork]
    exact sumGet g (fun x=>x.block.tree.energy)
  rw [sm,←p.step.head.m] at rootM
  rw [se,←p.step.head.m,mul_comm b.tree.mass,←PilotFrontier.Frozen.heightWork] at rootE
  have gs : r.blocks g=r.blocks left++r.blocks outer := (congrArg r.blocks parts.popped).trans (r.parts ..).1
  have target : blockEnergy (r.blocks outer)+gift.core.tree.energy=
      p.height*(blockMass (r.blocks outer)+gift.core.tree.mass) := by
    have T : transfer (r.rows g) p.height=p.height*blockMass (r.blocks g)-blockEnergy (r.blocks g)-
        (p.height*blockMass (bins g)-blockEnergy (bins g)) := by
      unfold transfer PilotFrontier.Frozen.reserve;rw [r.original];rfl
    rw [←rootM] at rootE
    rw [gs] at T
    simp only [blockMass,blockEnergy,List.map_append,List.sum_append] at T
    rw [gift.energy,gift.mass];dsimp only [left,outer,g,b] at T rootM rootE ⊢
    simp only [blockMass,blockEnergy] at rootM rootE ⊢
    nlinarith only [T,rootM,rootE]
  have under (X : Pair) (hx : X∈r.rows outer) : X.original.tree.height≤p.height := by
    obtain ⟨_,addressMem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨A,slotMem,rfl⟩ := List.mem_map.mp addressMem
    have inc : A∈g := by dsimp only [g];rw [parts.popped];exact List.mem_append_right _ slotMem
    obtain ⟨k,eq⟩ := List.mem_iff_get.mp inc
    have a := bal.before k
    change (g.get k).root.moment.height≤p.height at a
    rw [←Slot.h,eq] at a;exact a
  have actualsize : gift.core.tree.mass≤(blockMass (bins left)+b.tree.mass)+r.delta left+a (stop-1) := by
    have m := PilotFrontier.Frozen.changeMass (r.rows left)
    rw [r.original] at m;rw [gift.mass]
    change blockMass (r.blocks left)=blockMass (bins left)+r.delta left at m
    linarith only [m,add]
  have lift := PilotFrontier.Frozen.actualSpace (r.rows outer) (r.rows tail)
    (M:=blockMass (bins left)+b.tree.mass) (E:=blockEnergy (bins left)+b.tree.energy)
    (by rw [←r.append,r.original];exact raw) (r.append outer tail ▸ signed)
    (by simpa only [left,outer,b,add_comm p.atom.tree.mass,add_comm p.atom.tree.energy] using crossed) actualsize
  have enlarge (l : List Block) (m v u : ℝ) (lo : v≤u) (ok : space l m v) : space l m u := by
    induction l generalizing m with
    | nil => trivial
    | cons A l ih => exact ⟨ih _ ok.1,ok.2.trans lo⟩
  have bill := gift.fee
  rw [(r.parts ..).1,PilotFrontier.Frozen.rentAppend] at bill
  rw [(r.parts ..).1] at remaining
  have gonePaid := PilotFrontier.Frozen.paidSuffix _ _ remaining
  obtain ⟨G,word,m,_,h,fee⟩ := PilotFrontier.Frozen.joinAt (r.blocks outer) gift.core target
    (fun X hx=>by obtain ⟨A,mem,rfl⟩:=List.mem_map.mp hx;exact A.height_eq ▸ under A mem) gonePaid
    (by linarith only [bill]) (enlarge _ _ _ _ (sub_le_sub_right money _) lift)
  refine ⟨G,h,word,?_,⟨paid _ _ remaining,by linarith only [fee]⟩⟩
  have oldM := PilotFrontier.Frozen.changeMass (r.rows g)
  change blockMass (r.blocks g)=_ at oldM
  rw [r.original,gs] at oldM
  rw [m,gift.mass]
  dsimp only [g,left,outer,b,Register.delta] at *
  simp only [blockMass,List.map_append,List.sum_append] at oldM rootM ⊢
  linarith only [oldM,rootM]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (drift driftEq)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def signedInvoice (l : List (Slot n a C)) (select : Slot n a C→Bool) (charge : Slot n a C→ℝ) :=
  (l.map (fun X=>if select X then charge X/X.block.tree.height else 0)).sum

lemma invoiceObserved (l : List (Slot n a C)) (select : Slot n a C→Bool)
    (charge : Slot n a C→ℝ) (book : Fin n→ℝ) {bias : ℝ} (bn : 0≤bias)
    (sep : separated l) (price : rent (bins l)≤C)
    (ok : ∀X∈l,charge X≤Frozen.dot X.root.moment.weight book+bias*X.root.moment.mass) :
    signedInvoice l select charge≤Frozen.dot (weights l select) book+bias*C := by
  have h := (observed l select book (fun i=>charge (l.get i)) bn sep price
    (fun k=>ok _ (List.get_mem ..))).2.2
  have point (k : Fin l.length) : ratesAt l select k*charge (l.get k)=
      (if select (l.get k) then charge (l.get k)/(l.get k).block.tree.height else 0) := by
    unfold ratesAt
    split <;> simp [rootList,←Slot.h,div_eq_mul_inv,mul_comm]
  simp_rw [point] at h
  rw [sumGet l (fun X=>if select X then charge X/X.block.tree.height else 0)] at h
  exact h

lemma Register.wholeInvoice (r : Register) (l : List (Slot n a C)) :
    signedInvoice l (fun _=>true) r.change=drift (r.rows l) := by
  simp only [driftEq,signedInvoice,ite_true,Register.rows,address,List.map_map,Function.comp_def,
    Register.change,Register.pair]

lemma Page.localInvoice (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register) :
    signedInvoice L (fun X=>decide (f.domain.s≤X.left)) r.change=drift (r.rows parts.localRows) := by
  have eq : L=parts.localRows++(parts.older++p.step.rest) :=
    p.step.split.trans (by rw [parts.popped,List.append_assoc])
  rw [←r.wholeInvoice]
  unfold signedInvoice
  conv_lhs => arg 1; arg 2; rw [eq]
  rw [List.map_append,List.sum_append]
  have inner : parts.localRows.map (fun X=>if decide (f.domain.s≤X.left)=true then r.change X/X.block.tree.height else 0)=
      parts.localRows.map (fun X=>r.change X/X.block.tree.height) := by
    apply List.map_congr_left
    intro X hx
    simp [parts.includes _ hx]
  have outer : ((parts.older++p.step.rest).map (fun X=>if decide (f.domain.s≤X.left)=true then r.change X/X.block.tree.height else 0)).sum=0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    simp [Nat.not_le.mpr (parts.outside X hX)]
  rw [inner,outer];simp

lemma Page.localTrigger (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    (book : Fin n→ℝ) {bias q D : ℝ} (bn : 0≤bias) (sep : separated L) (money : rent (bins L)≤C)
    (past : obeys r L book bias) (localPrice : rent (bins parts.localRows)≤q-D)
    (failed : q<rent (r.blocks parts.localRows)) :
    D-bias*C<Frozen.dot (insideMap p) book := by
  have h := invoiceObserved L (fun X=>decide (f.domain.s≤X.left)) r.change book bn sep money past
  rw [p.localInvoice parts r] at h
  unfold drift at h
  rw [r.original] at h
  change rent (r.blocks parts.localRows)-rent (bins parts.localRows)≤Frozen.dot (insideMap p) book+bias*C at h
  linarith only [h,localPrice,failed]

lemma Page.postTrigger (p : Page n a C pos f L) (r : Register)
    (book : Fin n→ℝ) {bias D Y : ℝ} (bn : 0≤bias) (money : rent (bins p.after)≤C)
    (past : obeys r L book bias) (est : Forecast p r book bias Y)
    (failed : D<drift (r.rows p.step.rest)+Y/p.height) :
    D-bias*C<Frozen.dot (afterMap p) book := by
  let cash (X : Slot n a C) := if X.right=(p.id:ℕ)+1 then Y else r.change X
  have head : cash p.step.head=Y := by simp [cash,p.step.interval.2]
  have old (X : Slot n a C) (hx : X∈p.step.rest) : cash X=r.change X := by
    have lt := p.step.behind X hx
    simp only [cash,ite_eq_right (show X.right≠(p.id:ℕ)+1 by omega)]
  have h := invoiceObserved p.after (fun _=>true) cash book bn p.step.sep money (by
    intro X hx;rcases List.mem_cons.mp hx with rfl|mem
    · rw [head];exact est.replay
    · rw [old _ mem];exact past X (p.step.split ▸ List.mem_append_right _ mem))
  have ident : signedInvoice p.step.rest (fun _=>true) cash=drift (r.rows p.step.rest) := by
    rw [←r.wholeInvoice];unfold signedInvoice
    apply congrArg List.sum;apply List.map_congr_left;intro X hx;rw [old _ hx]
  change cash p.step.head/p.height+signedInvoice p.step.rest (fun _=>true) cash≤Frozen.dot (afterMap p) book+bias*C at h
  rw [head,ident] at h
  linarith only [h,failed]

end
end LogisticRenewal.PilotLedger.Snapshot
