import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalRegistry
import LongTails.Proofs.SeparableLogisticIsotonic.PilotPairedEnvelope

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (Pair)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def Page.atom (_p : Page n a C pos f L) := nominal a pos f.beginning f.domain.stop
def Page.height (p : Page n a C pos f L) := p.step.head.block.tree.height
def Page.factor (p : Page n a C pos f L) :=
  Frozen.factor (rootList p.step.gone) (reading (pos:=pos) f) p.height

def Register.change (r : Register) (X : Slot n a C) := (r.pair X.root.history.top.birth X.block).delta
def account (r : Register) (L : List (Slot n a C)) (k : Fin L.length) := r.change (L.get k)

structure Page.Balance (p : Page n a C pos f L) : Prop where
  slope : p.height≤p.atom.tree.height
  before : ∀i,(rootList p.step.gone i).height≤p.height
  volume : (∑i,(rootList p.step.gone i).mass)+p.atom.tree.mass=p.step.head.root.moment.mass
  energy : (∑i,(rootList p.step.gone i).mass*(rootList p.step.gone i).height)+
    p.atom.tree.mass*p.atom.tree.height=p.step.head.root.moment.mass*p.height

lemma Page.balance (p : Page n a C pos f L) (ord : ordered (bins L)) : p.Balance := by
  obtain ⟨_,sm,old,split,und,m,e⟩ := PilotFrontier.Frozen.pushStructure (bins L) p.atom ord
  have eq : bins p.step.gone=old := by
    apply List.append_cancel_right (bs:=bins p.step.rest)
    calc
      bins p.step.gone++bins p.step.rest=bins L := by simpa only [bins,List.map_append] using (congrArg bins p.step.split).symm
      _ = old++bins p.step.rest := by rw [p.step.popped];exact split
  rw [←eq] at und m e
  have root : p.step.head.block=(PilotFrontier.Frozen.pushAux (bins L) p.atom).2 := p.step.nominal
  refine ⟨by unfold Page.height;rw [root];exact sm,?_,?_,?_⟩
  · intro k
    rw [rootList,←Slot.h,Page.height,root]
    exact und _ (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)
  · rw [←p.step.head.m,root,m]
    have total := sumGet p.step.gone (fun X=>X.block.tree.mass)
    simp only [rootList,←Slot.m,bins,List.map_map,Function.comp_def];rw [total];ring
  · rw [←p.step.head.m,Page.height,mul_comm p.step.head.block.tree.mass,←PilotFrontier.Frozen.heightWork,
      root,e,mul_comm p.atom.tree.mass,←PilotFrontier.Frozen.heightWork]
    have total := sumGet p.step.gone (fun X=>X.block.tree.energy)
    simp only [rootList,←Slot.m,←Slot.h,bins,List.map_map,Function.comp_def]
    simp_rw [mul_comm (Slot.block _).tree.mass,←PilotFrontier.Frozen.heightWork]
    rw [total];ring

lemma Page.linear (p : Page n a C pos f L) (bal : p.Balance) :
    (∀i,0≤p.factor i ∧ p.factor i≤2) ∧
    p.atom.tree.mass/2+∑i,p.factor i*(rootList p.step.gone i).mass≤p.step.head.root.moment.mass := by
  let l := p.atom.tree.height
  let H := p.height
  let τ := reading (pos:=pos) f
  have lp : 0<l := p.atom.height_pos
  have hp : 0<H := p.step.head.block.height_pos
  have ht : H≤l := bal.slope
  have higher : l≤τ := readingAbove f p.point
  have aft (k) := bal.before k
  have fn (i : Fin p.step.gone.length) : 0≤p.factor i ∧ p.factor i≤2 := by
    have h := aft i
    have lo := (p.step.gone.get i).root.valid.height_pos
    change 0≤(2*τ-(rootList p.step.gone i).height)/(2*τ-H) ∧ _≤2
    have den : 0<2*τ-H := by linarith only [ht,higher,lp]
    refine ⟨div_nonneg (by linarith only [h,ht,higher,lp]) den.le,(div_le_iff₀ den).mpr ?_⟩
    change 0<(rootList p.step.gone i).height at lo
    linarith only [ht,higher,lo]
  refine ⟨fn,?_⟩
  have room := MixedPilot.atomMassAllowance (fun i=>(rootList p.step.gone i).mass)
    (fun i=>(rootList p.step.gone i).height) p.atom.mass_pos.le hp.le lp ht bal.volume bal.energy
  apply le_trans _ room
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (p.step.gone.get i).root.valid.mass_pos.le
  apply (div_le_div_iff₀ (by linarith only [lp,ht,higher]:0<2*τ-H) (by linarith only [lp,ht]:0<2*l-H)).mpr
  have yes := mul_nonneg (sub_nonneg.mpr higher) (sub_nonneg.mpr (aft i))
  change _ ≤ _
  change (2*τ-(rootList p.step.gone i).height)*(2*l-H) ≤ (2*l-(rootList p.step.gone i).height)*(2*τ-H)
  nlinarith only [yes]

lemma Page.reserves (p : Page n a C pos f L) (r : Register) {Y err : ℝ} (bal : p.Balance)
    (past : ∀k,-(rootList p.step.gone k).mass/32≤account r p.step.gone k ∧
      account r p.step.gone k≤(rootList p.step.gone k).mass/4)
    (transition : Y=(∑k,p.factor k*account r p.step.gone k)+err)
    (lo : -p.atom.tree.mass/64≤err) (hi : err≤p.atom.tree.mass/8) :
    -p.step.head.root.moment.mass/32≤Y ∧ Y≤p.step.head.root.moment.mass/4 := by
  obtain ⟨positive,cap⟩ := p.linear bal
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (past k).1 (positive k).1)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (past k).2 (positive k).1)
  simp only [←mul_div_assoc,mul_neg,←Finset.sum_div,Finset.sum_neg_distrib] at lower
  simp only [←mul_div_assoc,←Finset.sum_div] at upper
  constructor <;> linarith only [lower,upper,transition,lo,hi,cap]

lemma Page.replay (p : Page n a C pos f L) (r : Register) (book : Fin n→ℝ) {Y charge bias : ℝ}
    (bal : p.Balance) (bn : 0≤bias)
    (past : ∀k,account r p.step.gone k≤Frozen.dot (rootList p.step.gone k).weight book+bias*(rootList p.step.gone k).mass)
    (transition : Y≤(∑k,p.factor k*account r p.step.gone k)+book p.id+charge)
    (tiny : charge≤bias*(p.atom.tree.mass/2)) :
    Y≤Frozen.dot p.step.head.root.moment.weight book+bias*p.step.head.root.moment.mass := by
  obtain ⟨positive,cap⟩ := p.linear bal
  rw [p.step.weight]
  exact Frozen.replay p.id (rootList p.step.gone) p.factor (account r p.step.gone) book (H:=p.height)
    (fun k=>(positive k).1) bn past transition tiny cap

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (Pair deltaMass transfer heightWork)
noncomputable section
variable {n : ℕ} {a : ℕ → ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma transferCons (A : Pair) (L : List Pair) (H : ℝ) :
    transfer (A::L) H=(H-A.original.tree.height)*A.delta+transfer L H := by
  change PilotFrontier.Frozen.reserve (A.actual::_) H-PilotFrontier.Frozen.reserve (A.original::_) H=_
  rw [PilotFrontier.Frozen.reserveCons,PilotFrontier.Frozen.reserveCons,A.height_eq]
  unfold Pair.delta transfer PilotFrontier.Frozen.actuals PilotFrontier.Frozen.originals;ring

def Page.mixChange (p : Page n a C pos f L) (r : Register) := ∑i,p.factor i*account r p.step.gone i

lemma Page.transferEq (p : Page n a C pos f L) (r : Register) (bal : p.Balance) :
    let τ := reading (pos:=pos) f
    let rows := r.rows p.step.gone
    p.mixChange r=deltaMass rows+transfer rows p.height/(2*τ-p.height) := by
  intro τ rows
  let H := p.height
  have higher := readingAbove f p.point
  have den : 0<2*τ-H := by
    change p.atom.tree.height≤τ at higher;have h := bal.slope
    dsimp only [H];linarith only [h,higher,p.atom.height_pos]
  have coeff (l : List Pair) :
      (l.map (fun X=>(2*τ-X.original.tree.height)/(2*τ-H)*X.delta)).sum=
      deltaMass l+transfer l H/(2*τ-H) := by
    induction l with
    | nil => simp [deltaMass,transfer,PilotFrontier.Frozen.reserve,PilotFrontier.Frozen.actuals,PilotFrontier.Frozen.originals,blockMass,blockEnergy]
    | cons X l ih =>
      rw [List.map_cons,List.sum_cons,ih,transferCons]
      change _=X.delta+deltaMass l+_
      field_simp [den.ne'];ring
  have price := sumGet p.step.gone (fun X=>(2*τ-X.block.tree.height)/(2*τ-H)*r.change X)
  calc
    p.mixChange r=_ := by
      simpa only [Page.mixChange,Page.factor,Frozen.factor,rootList,←Slot.h,account,τ,H] using price
    _ = _ := by
      simpa only [rows,Register.rows,address,List.map_map,Function.comp_def,Register.change,Register.pair,H] using coeff rows

lemma Page.weightRoom (p : Page n a C pos f L) (r : Register) (bal : p.Balance)
    (corr : PilotFrontier.Frozen.corridor (r.rows p.step.gone)) :
    let B := p.atom.tree.mass
    let l := p.atom.tree.height
    let H := p.height
    let T := transfer (r.rows p.step.gone) H
    (-(B*(l-H))/32≤T) ∧ T≤B*(l-H)/4 := by
  intro B l H T
  have below (X : Pair) (hx : X∈r.rows p.step.gone) : X.original.tree.height≤H := by
    obtain ⟨_,before,rfl⟩ := List.mem_map.mp hx
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp before
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hZ
    have bound := bal.before k
    change (p.step.gone.get k).root.moment.height≤H at bound
    rw [←Slot.h,hk] at bound;exact bound
  have lim := PilotFrontier.Frozen.transferBounds _ corr below
  change -PilotFrontier.Frozen.reserve _ H/32≤T ∧ T≤PilotFrontier.Frozen.reserve _ H/4 at lim
  rw [r.original] at lim
  have sums : (∑i,(rootList p.step.gone i).mass)=blockMass (bins p.step.gone) := by
    simp only [rootList,←Slot.m,blockMass,bins,List.map_map,Function.comp_def]
    exact sumGet p.step.gone (fun X=>X.block.tree.mass)
  have quads : (∑i,(rootList p.step.gone i).mass*(rootList p.step.gone i).height)=blockEnergy (bins p.step.gone) := by
    simp only [rootList,←Slot.m,←Slot.h,blockEnergy,bins,List.map_map,Function.comp_def]
    simp_rw [mul_comm (Slot.block _).tree.mass,←heightWork]
    exact sumGet p.step.gone (fun X=>X.block.tree.energy)
  have vol := bal.volume
  have en := bal.energy
  rw [sums] at vol
  rw [quads,←vol] at en
  have id : PilotFrontier.Frozen.reserve (bins p.step.gone) H = B*(l-H) := by
    unfold PilotFrontier.Frozen.reserve;dsimp only [B,l,H];nlinarith only [en]
  rwa [id] at lim

def obeys (r : Register) (L : List (Slot n a C)) (x : Fin n→ℝ) (bias : ℝ) :=
  ∀X∈L,r.change X≤Frozen.dot X.root.moment.weight x+bias*X.root.moment.mass

def sound (r : Register) (L : List (Slot n a C)) :=
  ∀X∈L,-X.root.moment.mass/32≤r.change X ∧ r.change X≤X.root.moment.mass/4

lemma Register.width (r : Register) (L : List (Slot n a C)) (ok : sound r L) : PilotFrontier.Frozen.corridor (r.rows L) := by
  intro X hx
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hx
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp mem
  have w := ok B hB
  change -B.block.tree.mass/32≤r.change B ∧ r.change B≤B.block.tree.mass/4
  rw [B.m];exact w

structure Forecast (p : Page n a C pos f L) (r : Register) (book : Fin n→ℝ) (bias Y : ℝ) : Prop where
  floor : -p.step.head.root.moment.mass/32≤Y
  ceiling : Y≤p.step.head.root.moment.mass/4
  replay : Y≤Frozen.dot p.step.head.root.moment.weight book+bias*p.step.head.root.moment.mass

lemma Page.forecast (p : Page n a C pos f L) (r : Register) (book : Fin n→ℝ) {bias Y err : ℝ}
    (bal : p.Balance) (bn : 0≤bias) (past : obeys r L book bias) (corr : sound r L)
    (actual : Y=p.mixChange r+err)
    (lo : -p.atom.tree.mass/64≤err) (hi : err≤p.atom.tree.mass/8)
    (drift : err≤book p.id+bias*(p.atom.tree.mass/2)) : Forecast p r book bias Y := by
  have mem (k:Fin p.step.gone.length) : p.step.gone.get k∈L := by
    have incl : p.step.gone.get k∈p.step.gone++p.step.rest := List.mem_append_left _ (List.get_mem ..)
    exact Eq.mpr (congrArg (fun t=>p.step.gone.get k∈t) p.step.split) incl
  have ⟨a,b⟩ := p.reserves r bal (fun k=>corr _ (mem k)) actual lo hi
  refine ⟨a,b,p.replay r book bal bn (fun k=>past _ (mem k)) ?_ le_rfl⟩
  change Y≤p.mixChange r+book p.id+bias*(p.atom.tree.mass/2)
  linarith only [actual,drift]

end
end LogisticRenewal.PilotLedger.Snapshot
