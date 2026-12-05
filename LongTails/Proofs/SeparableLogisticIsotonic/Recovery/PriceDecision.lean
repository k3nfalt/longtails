import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RollbackFloor
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.DonorOffer

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (Pair actuals originals drift capDrift capSuffix)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def ClampWord (z M C R previous : ℝ) (J : ℕ) (W : List (ℝ×ℝ)) :=
  let P := max C (2*(R+1))
  W=[(z,1)] ∨ ∃(x rad : ℝ) (t : ℕ),0<t ∧ t≤J+1 ∧ 0<x ∧ x≤previous ∧ min previous (M/(2*P))/3≤x ∧
    0<rad ∧ rad≤1 ∧ W=Motif.word (raw x) (fun _=>1) 0 t++[(M-M/(2*P),rad)] ∧
    M-M/(2*P)≤4*P*raw x (t-1) ∧ M/2≤M-M/(2*P)

lemma suffixFunded {U : ℝ} (front back : List Block) (ok : funded (front++back) U) : funded back U := by
  induction front with
  | nil => exact ok
  | cons A front ih => exact ih ok.1

lemma Page.clamped (p : Page n a C pos f L) (r : Register) (old : Aligned pos f.beginning L)
    (meas : measurable L) (book : Fin n→ℝ) {Y d bias U R grain : ℝ} {J : ℕ}
    (money : C+d+520≤U) (space : SafePile (r.rows L) d U) (prior : obeys r L book bias)
    (width : sound r L) (est : Forecast p r book bias Y) (bal : p.Balance)
    (floor : -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y)
    (nom : rent (bins p.after)≤C) (rp : 0≤R) (rise : ∀i,i+1<f.domain.stop → a (i+1)≤R*a i)
    (gp : 0<grain) (room : (p.step.head.block.tree.mass+min 0 Y)/(2*max C (2*(R+1)))≤grain*((2:ℝ)^(J+1)-1)) :
    let M := p.step.head.block.tree.mass+min 0 Y
    ∃v : Saved p.step.head.block,
      ClampWord (a (f.domain.stop-1)) M C R grain J v.cell.tree.word ∧
      v.cell.tree.mass=M ∧
      obeys (r.write p.id p.step.head.block v) p.after book bias ∧
      sound (r.write p.id p.step.head.block v) p.after ∧
      SafePile ((r.write p.id p.step.head.block v).rows p.after) d U := by
  intro M
  let t := r.rows p.step.rest
  have rd := (congrArg r.rows p.step.split).trans (r.append ..)
  have sd : drift t≤d := capDrift _ (capSuffix _ _ (rd ▸ space.cash))
  have nf : rent (originals t)+p.step.head.block.rent≤C := by rw [show originals t=bins p.step.rest from r.original _];exact nom
  have past : funded (actuals t) U := suffixFunded (r.blocks p.step.gone) (actuals t)
    ((show actuals (r.rows L)=r.blocks p.step.gone++actuals t from (congrArg r.blocks p.step.split).trans (r.parts ..).1) ▸ space.paid)
  let D := U-C-520
  have md : d≤D := by dsimp only [D];linarith only [money]
  have id : C+D+520=U := by dsimp only [D];ring
  obtain ⟨X,original,δ,paid,_,w⟩ := p.clampedOutput old bal t rp rise floor (id ▸ past) nf (sd.trans md) gp room
  let v : Saved p.step.head.block := savedBlock X.actual (X.height_eq.trans (congrArg (fun q : Block=>q.tree.height) original))
  have mass : v.cell.tree.mass-p.step.head.block.tree.mass=min 0 Y := by
    change X.actual.tree.mass-p.step.head.block.tree.mass=_
    rw [←original];exact δ
  have clamp : drift t+min 0 Y/p.height≤d := by
    have hh : 0<p.height := p.step.head.block.height_pos
    exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (min_le_left (0:ℝ) Y) hh.le)).trans sd
  rw [id] at paid
  obtain ⟨inv,fit,safe⟩ := p.writeSafe r v meas book prior width space est.truncate mass paid clamp
  exact ⟨v,w,by dsimp only [M];linarith only [mass],inv,fit,safe⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Pair actuals originals drift capped)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.decidePrice (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    (book : Fin n→ℝ) {D d bias Y : ℝ} (bn : 0≤bias) (old : Aligned pos f.beginning L)
    (ready : Ready a pos C D f.domain) (nom : rent (bins L)≤C) (after : rent (bins p.after)≤C)
    (prior : obeys r L book bias) (est : Forecast p r book bias Y)
    (target : ℝ) (localGap : target≤D-bias*C) (globalGap : target≤d-bias*C) :
    (rent (r.blocks parts.localRows)≤f.domain.q ∧ drift (r.rows p.step.rest)+Y/p.height≤d) ∨
      ∃w∈p.maps,target≤Frozen.dot w book := by
  classical
  by_cases paid : rent (r.blocks parts.localRows)≤f.domain.q
  · by_cases pass : drift (r.rows p.step.rest)+Y/p.height≤d
    · exact Or.inl ⟨paid,pass⟩
    · exact Or.inr ⟨afterMap p,Finset.mem_insert_self ..,globalGap.trans
        (p.postTrigger r book bn after prior est (lt_of_not_ge pass)).le⟩
  · have lt := p.point.source.length_pos
    have invoice := p.localTrigger parts r book bn old.intervals nom prior
      (parts.price ready (by omega)) (lt_of_not_ge paid)
    exact Or.inr ⟨insideMap p,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),localGap.trans invoice.le⟩

def Stored (p : Page n a C pos f L) (r : Register) (book : Fin n→ℝ) (bias d U : ℝ)
    (v : Saved p.step.head.block) :=
  let next := r.write p.id p.step.head.block v
  obeys next p.after book bias ∧ sound next p.after ∧ SafePile (next.rows p.after) d U

lemma Page.select (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {A D d bias U u R grain : ℝ} {J : ℕ} (np : 0<n) (ap : 0<A) (ws : List Entry) (y : Draws n)
    (tests : ℕ→Finset (Fin n→ℝ)) (here : Located tests p)
    (ready : Ready a pos C D f.domain) (old : Aligned pos f.beginning L) (meas : measurable L)
    (source : f.domain.s≤f.beginning) (prior : obeys r L y.book bias) (width : sound r L)
    (space : SafePile (r.rows L) d U) (bn : 0≤bias) (money : C+d+520≤U)
    (nom : rent (bins L)≤C) (after : rent (bins p.after)≤C)
    (localGap : A^440/16≤D-bias*C) (globalGap : A^440/16≤d-bias*C)
    (up : u≤a (f.domain.stop-1))
    (forecast : Forecast p r y.book bias (r.delta p.step.gone+u))
    (floor : -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤r.delta p.step.gone+u)
    (rp : 0≤R) (rise : ∀i,i+1<f.domain.stop → a (i+1)≤R*a i) (gp : 0<grain)
    (room : (p.step.head.block.tree.mass+min 0 (r.delta p.step.gone+u))/(2*max C (2*(R+1)))≤grain*((2:ℝ)^(J+1)-1))
    (normal : List (ℝ×ℝ)→Prop)
    (supply : rent (r.blocks parts.localRows)≤f.domain.q → ∃o : Offer p parts r u U,normal o.core.tree.word) :
    let Y := r.delta p.step.gone+u
    let M := p.step.head.block.tree.mass+min 0 Y
    let qtest := fun w : Fin n→ℝ=>Frozen.angular ws (clockId np) (lottery a np) Draws.book w (fun i=>a i) ap
    ∃v : Saved p.step.head.block, Stored p r y.book bias d U v ∧
      ((∃core,normal core ∧ v.cell.tree.word=word (r.blocks parts.older)++core) ∨
       (v.cell.tree.mass=M ∧ ClampWord (a (f.domain.stop-1)) M C R grain J v.cell.tree.word ∧
        coveredBy ws y tests qtest p.step.head.left f.domain.stop)) := by
  intro Y M qtest
  have ord : ordered (bins L) := old.nominal ▸ (PilotFrontier.Frozen.streamSpan a pos 0 f.beginning).2
  have bal := p.balance ord
  rcases p.decidePrice parts r y.book bn old ready nom after prior forecast _ localGap globalGap with ⟨can,post⟩|⟨w,m,hit⟩
  · obtain ⟨o,cert⟩ := supply can
    obtain ⟨G,cal,shape,mass,paid⟩ := p.spliced parts r ord bal ready source space.cash
      (by linarith only [money]) space.paid up o
    let v : Saved p.step.head.block := savedBlock G cal
    have delta : v.cell.tree.mass-p.step.head.block.tree.mass=Y := by
      change G.tree.mass-p.step.head.block.tree.mass=Y
      change G.tree.mass=p.step.head.block.tree.mass+Y at mass
      linarith only [mass]
    have yes := p.writeSafe r v meas y.book prior width space forecast delta paid post
    exact ⟨v,yes,Or.inl ⟨_,cert,shape⟩⟩
  · obtain ⟨v,shape,mass,stored⟩ := p.clamped r old meas y.book money space prior width forecast bal floor after rp rise gp room
    exact ⟨v,stored,Or.inr ⟨mass,shape,here.paid ap np ws y w m hit⟩⟩

end
end LogisticRenewal.PilotLedger.Snapshot
