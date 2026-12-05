import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalCrop
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PriceDecision

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (actuals transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma emptyLocal (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s)
    (base : f.beginning=f.domain.s) : parts.localRows=[] := by
  have nil := parts.inner
  rw [base,Nat.sub_self] at nil
  have len := congrArg List.length nil
  change (bins parts.localRows).length=0 at len
  simpa only [bins,List.length_map,List.length_eq_zero_iff] using len

lemma restoreAtom (p : Page n a C pos f L) {D Q Δ : ℝ} {cfg : Sizes}
    (ready : Ready a pos C D f.domain) (base : f.beginning=f.domain.s) (cost : f.domain.q-D≤Q)
    (engine : LowLocal.Engine a Q Δ cfg) :
    ∃B : Block, B.tree.mass=p.atom.tree.mass ∧ B.tree.energy=p.atom.tree.energy ∧
      B.tree.fee≤f.domain.q-D+Δ ∧ Output a f.beginning (f.domain.stop-f.beginning) B.tree.word cfg := by
  let s := f.beginning
  let k := f.domain.stop-f.beginning
  have kp : 0<k := p.point.source.length_pos
  have orig : tests a (fun i=>a i^2) s k (f.domain.q-D) := by dsimp only [s,k];rw [base];exact ready.source
  have one : LowLocal.eOne a=(fun i=>a i^2) := by funext i;simp [LowLocal.eOne,pulseEnergy]
  have non := orig 0 kp (fun _=>1) (fun _=>zero_lt_one) monotone_const
  simp at non
  have seg : Segment a (fun i=>a i^2) s k p.atom := p.point.source
  have ht : height a (fun i=>a i^2) s k=p.atom.tree.height := by rw [p.atom.attained,seg.mass,seg.energy];rfl
  obtain ⟨B,support,fee,shape⟩ := engine.closed s k (f.domain.q-D) kp (sub_nonneg.mpr non) cost (one ▸ orig)
    (by rw [one,ht];exact seg.above)
  have bm := support.mass
  have be := support.energy
  rw [one] at be
  exact ⟨B,bm.trans seg.mass.symm,be.trans seg.energy.symm,fee,shape⟩

lemma Page.smallOffer (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    (base : f.beginning=f.domain.s) (kind : f.kind=.atom) {D d U Q Δ : ℝ} {cfg : Sizes}
    (ready : Ready a pos C D f.domain) (cost : f.domain.q-D≤Q) (engine : LowLocal.Engine a Q Δ cfg)
    (size : p.atom.tree.mass≤2*a (f.domain.stop-1)) (cash : C+d+Δ≤U) (dn : 0≤D)
    (space : SafePile (r.rows L) d U) (bal : p.Balance) (good : sound r L)
    (book : Fin n→ℝ) {bias : ℝ} (bn : 0≤bias) (prior : obeys r L book bias) (blank : 0=book p.id) :
    let B := p.atom.tree.mass
    ∃(s : ℝ) (gift : Offer p parts r (B*s) U) (W : List (ℝ×ℝ)),
      Output a f.beginning (f.domain.stop-f.beginning) W cfg ∧
      gift.core.tree.word=W.map (fun x=>((1+s)*x.1,x.2)) ∧ -(1:ℝ)/32≤s ∧ s≤1/8 ∧
      B*s≤a (f.domain.stop-1) ∧
      Forecast p r book bias (r.delta p.step.gone+B*s) ∧
      -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤r.delta p.step.gone+B*s := by
  intro B
  have late : reading (pos:=pos) f=p.atom.tree.height := by unfold reading;rw [kind];exact ite_eq_left size
  obtain ⟨rest,m,e,fee,out⟩ := restoreAtom p ready base cost engine
  have bill := parts.allowance r ready space.cash cash
  obtain ⟨s,gift,w,sl,su,t,eq,lo,hi⟩ := p.smallLow (U:=U) parts r (emptyLocal p parts base) bal (p.poppedWidth r good)
    late size rest m e (by linarith only [fee,bill,dn])
  let Y := r.delta p.step.gone+B*s
  let err := Y-p.mixChange r
  have ident : Y=p.mixChange r+err := by dsimp only [err];ring
  have rise : err≤B/8 := by change err≤0 at hi;linarith only [hi,p.atom.mass_pos]
  have est := p.forecast r book (Y:=Y) (err:=err) bal bn prior good ident lo rise
    (by rw [←blank,zero_add];exact hi.trans (mul_nonneg bn (div_nonneg p.atom.mass_pos.le (by norm_num))))
  exact ⟨s,gift,_,out,w,sl,su,t,est,p.scaledClipFloor bal r (p.poppedWidth r good) sl eq rfl⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (Pair actuals originals transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.highCrop (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {s m : ℕ} {q h D d U K : ℝ} {J : ℕ} (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (long : a (s+m)≤roll a s m) (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain)
    (dp : 2^40≤D) (budget : C+d+12≤U) (cap : PilotFrontier.Frozen.capped (r.rows L) d)
    (actual : funded (r.blocks L) U) (paid : rent (r.blocks parts.localRows)≤q)
    (good : sound r L) (bal : p.Balance) (amp : ∀i,1≤a i) (kb : 1≤K) (qk : q≤K)
    (room : demand (roll a s m) (2*a (s+m)) h q≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    let S := roll a s m
    let z := a (s+m)
    let b := demand S (2*z) h q
    let T := transfer (r.rows p.step.gone) p.height
    let y := T/(2*z-p.height)
    let share := 1-b/blockMass (r.blocks parts.localRows)
    ∃ (x rad : ℝ) (t : ℕ) (gift : Offer p parts r y U),
      7/8≤share ∧ share≤1 ∧ 0<t ∧ t≤J+1 ∧ RawHardware.seed K/3≤x ∧ x≤RawHardware.seed K ∧
      MixedPilot.mass x t=b ∧ 0<rad ∧ rad≤1 ∧
      gift.core.tree.word=(word (r.blocks parts.localRows)).map (fun v=>(share*v.1,v.2))++
        Motif.word (raw x) (fun _=>1) 0 t++[(z+y,rad)] ∧
      -z/4≤y ∧ y≤z ∧ r.delta p.step.gone+y=p.mixChange r := by
  intro S z b T y share
  have sp : 0<S := roll_pos a pos s data.nonempty
  have zp : 0<z := pos _
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have price : f.domain.q=q := congrArg Span.q dom
  have last : f.domain.stop-1=s+m := by omega
  obtain ⟨bp,dq,dose,small⟩ := hardDose data (dom ▸ ready) dp
  have qp : 0<q := by linarith only [dp,dq]
  have pool : originals (r.rows parts.localRows)=PilotFrontier.Frozen.stream a pos s [] m := by
    rw [r.original,parts.inner,start,beg,Nat.add_sub_cancel_left]
  obtain ⟨ml,base,bounds⟩ := localHard data pool amp (dom ▸ ready) (show 0≤D by linarith only [dp])
  have funds := p.localFunds parts r good actual
  have allowance := parts.allowance r ready cap budget
  rw [price] at allowance
  let U₀ := U-rent (r.blocks (parts.older++p.step.rest))
  have rich : q+12≤U₀ := by dsimp only [U₀];linarith only [allowance]
  have ⟨mp,ht,en,tune⟩ := atSingle p (by omega)
  rw [last] at mp ht en tune
  have hz : p.height≤z := bal.slope.trans ht.le
  have hp : 0<p.height := p.step.head.block.height_pos
  have boundsT := p.weightRoom r bal (p.poppedWidth r good)
  dsimp only at boundsT
  rw [mp,ht] at boundsT
  change -(z*(z-p.height))/32≤T ∧ T≤z*(z-p.height)/4 at boundsT
  have ⟨yl,yu,_,_⟩ := splitResponse (b:=0) zp hp hz le_rfl boundsT.1 boundsT.2
  let stack := r.blocks parts.localRows
  have amounts := PilotFrontier.Frozen.massBounds _ funds.width
  rw [ml] at amounts
  have loads (X : Block) (hx : X∈stack) : 1≤X.tree.height ∧ X.tree.height≤h := by
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hx
    rw [P.height_eq];exact bounds _ hP
  have slack := PilotFrontier.Frozen.prefixRich _ funds.width (fun P hx=>(bounds _ hx).2)
    qp sp.le zp.le ml data.hard.le base
  obtain ⟨B,x,rad,t,kl,ku,tp,tu,xl,xu,dm,rp,ru,w,m,e,fee⟩ := cropAt stack sp
    (show 1/2≤z by have u : 1≤z := amp _;linarith only [u]) data.positive.le qp bp dose small long amounts.1
    (by have u : 4*blockMass stack≤5*S := amounts.2;linarith only [u,sp])
    (PilotFrontier.Frozen.totalsBelow _ (fun X hx=>(loads X hx).2)) slack yl yu funds.sorted funds.paid paid rich loads kb qk room
  have shift : y*(2*z-p.height)=T := div_mul_cancel₀ _ (by linarith only [hz,hp]:0<2*z-p.height).ne'
  refine ⟨x,rad,t,⟨B,?_,?_,?_⟩,kl,ku,tp,tu,xl,xu,dm,rp,ru,w,yl,yu,?_⟩
  · rw [mp,m];change blockMass stack+(z+y)=blockMass stack+z+y;ring
  · rw [en,e];change blockEnergy stack+z^2+2*z*y=blockEnergy stack+z^2+T+p.height*y;nlinarith only [shift]
  · change B.tree.fee≤U₀ at fee;dsimp only [U₀] at fee;linarith only [fee]
  · exact ((congrArg (fun v=>r.delta p.step.gone+T/(2*v-p.height)) tune).symm).trans (p.transferEq r bal).symm

end
end LogisticRenewal.PilotLedger.Snapshot
