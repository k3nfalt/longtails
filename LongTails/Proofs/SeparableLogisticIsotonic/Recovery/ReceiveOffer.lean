import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SavedResources

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (Pair actuals originals stream pushAux unitHeight)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma hardDose {s m : ℕ} {q h D : ℝ} (data : AtLast a (fun i=>a i^2) s m q h)
    (ready : Ready a pos C D (span s (m+1) q)) (dp : 2^40≤D) :
    let S := roll a s m
    let z := a (s+m)
    let b := demand S (2*z) h q
    0<b ∧ D≤q ∧ Dose S (2*z) h q b ∧ 32*b≤z := by
  intro S z b
  have sp : 0<S := roll_pos _ pos s data.nonempty
  have ap : 0<z := pos _
  have src := ready.source
  simp only [span,Nat.add_sub_cancel_left] at src
  have previous := (div_le_iff₀ data.positive).mp (old_room _ _ s m data.positive src (data.prior m le_rfl))
  change S≤(q-D)*h at previous
  have hard := data.hard.le
  change q*h≤S+2*z at hard
  have dq : D≤q := by
    by_contra! bd
    nlinarith only [previous,sp,mul_neg_of_neg_of_pos (sub_neg.mpr bd) data.positive]
  have qp : 0<q := by linarith only [dp,dq]
  have bp : 0<b := (mul_pos (by norm_num : 0<(256:ℝ)) data.positive).trans_le (le_max_left ..)
  have doses := dose sp (by linarith only [ap]:0<2*z) qp hard (b:=b) le_rfl (by linarith only [bp])
  have small := smallDose (α:=1) (by linarith only [ap]:0<2*z) data.positive dq dp (by linarith only [dp])
    (by nlinarith only [previous,mul_nonneg (show 0≤D by linarith only [dp]) data.positive.le])
    (by nlinarith only [previous,hard]) doses
  refine ⟨bp,dq,doses,?_⟩
  apply le_of_sq_le_sq _ ap.le
  nlinarith only [small.2.1,mul_le_mul_of_nonneg_right dp (sq_nonneg b)]

lemma atSingle (p : Page n a C pos f L) (one : f.beginning+1=f.domain.stop) :
    let z := a (f.domain.stop-1)
    p.atom.tree.mass=z ∧ p.atom.tree.height=z ∧ p.atom.tree.energy=z^2 ∧ reading (pos:=pos) f=z := by
  intro z
  have left : f.domain.stop-1=f.beginning := by omega
  have eq : p.atom=PilotFrontier.Frozen.unitBlock z (pos _) := by
    simp only [Page.atom,nominal,left,Nat.sub_self,stream,pushAux,z]
  have hm : p.atom.tree.mass=z := by rw [eq];change 0+z=z;ring
  have he : p.atom.tree.energy=z^2 := by rw [eq];change 0+(z*1)^2=z^2;ring
  have hh : p.atom.tree.height=z := by rw [eq];exact unitHeight ..
  refine ⟨hm,hh,he,?_⟩
  change (match f.kind with | .atom => if p.atom.tree.mass≤2*z then p.atom.tree.height else z | _ => z)=z
  rw [hm,hh];cases f.kind <;> simp

lemma hardParts (p : Page n a C pos f L) (old : Aligned pos f.beginning L) (measure : measurable L)
    {s m : ℕ} {q h D : ℝ} (dom : f.domain=span s (m+1) q) (beginAt : f.beginning=s+m)
    (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain) (large : 16≤D) :
    Nonempty (PartitionAt p f.domain.s) := by
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have start : f.domain.s=s := congrArg Span.s dom
  have one : f.beginning+1=f.domain.stop := by omega
  have last : f.domain.stop-1=s+m := by omega
  have atom : p.atom=PilotFrontier.Frozen.unitBlock (a (s+m)) (pos _) := by
    simp only [Page.atom,nominal,last,beginAt,Nat.sub_self,stream,pushAux]
  have src := ready.source
  rw [start,stop,Nat.add_sub_cancel_left,show f.domain.q=q from congrArg Span.q dom] at src
  have pops := (PilotFrontier.Frozen.sealsLocal a pos s m data.prior (data.full pos src large)).1
  apply wholeParts p old measure ready (by omega) (by omega)

  rw [start,beginAt,Nat.add_sub_cancel_left,atom]
  exact pops

lemma Page.linearOffer (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {U z b y debit : ℝ} (mass : p.atom.tree.mass=z) (energy : p.atom.tree.energy=z^2)
    (τ : reading (pos:=pos) f=z) (bal : p.Balance)
    (eq : (2*z-p.height)*y=PilotFrontier.Frozen.transfer (r.rows p.step.gone) p.height+p.height*b)
    (block : Block) (m : block.tree.mass=blockMass (r.blocks parts.localRows)+b+(z+y)-debit)
    (e : block.tree.energy=blockEnergy (r.blocks parts.localRows)+z^2+2*z*y-p.height*debit)
    (bill : rent (r.blocks (parts.older++p.step.rest))+block.tree.fee≤U) :
    let u := b+y-debit
    ∃gift : Offer p parts r u U,gift.core=block ∧
      r.delta p.step.gone+u=p.mixChange r+(2*z*b/(2*z-p.height)-debit) := by
  intro u
  refine ⟨⟨block,?_,?_,bill⟩,rfl,?_⟩
  · rw [mass,m];dsimp only [u];ring
  · rw [energy,e];dsimp only [u];nlinarith only [eq]
  · have line := (p.transferEq r bal).trans (congrArg
      (fun t=>r.delta p.step.gone+PilotFrontier.Frozen.transfer (r.rows p.step.gone) p.height/(2*t-p.height)) τ)
    rw [line]
    have hp : 0<p.height := p.step.head.block.height_pos
    have up : p.height≤z := bal.slope.trans ((readingAbove f p.point).trans τ.le)
    have den : 0<2*z-p.height := by linarith only [hp,up]
    dsimp only [u];field_simp [den.ne'];nlinarith only [eq]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (Pair actuals originals transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.poppedWidth (p : Page n a C pos f L) (r : Register) (good : sound r L) :
    PilotFrontier.Frozen.corridor (r.rows p.step.gone) := by
  apply r.width
  exact fun X hx=>good _ (p.step.split ▸ List.mem_append_left _ hx)

lemma Page.receiveHigh (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {s m : ℕ} {q h D d U K : ℝ} {J : ℕ} (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain)
    (dp : 2^40≤D) (budget : C+d+12≤U) (cap : PilotFrontier.Frozen.capped (r.rows L) d)
    (actual : funded (r.blocks L) U) (paid : rent (r.blocks parts.localRows)≤q)
    (good : sound r L) (bal : p.Balance) (amp : ∀i,1≤a i) (kb : 1≤K) (qk : q≤K)
    (room : demand (roll a s m) (2*a (s+m)) h q≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    let S := roll a s m
    let z := a (s+m)
    let b := demand S (2*z) h q
    let T := transfer (r.rows p.step.gone) p.height
    ∃ (y init rad : ℝ) (t : ℕ) (gift : Offer p parts r (b+y) U),
      0<t ∧ t≤J+1 ∧ RawHardware.seed K/3 ≤ init ∧ init≤RawHardware.seed K ∧
      MixedPilot.mass init t=b ∧ 0<rad ∧ rad≤1 ∧
      gift.core.tree.word=word (r.blocks parts.localRows)++Motif.word (MixedPilot.raw init) (fun _=>1) 0 t++[(z+y,rad)] ∧
      (2*z-p.height)*y=T+p.height*b ∧ b+y≤z ∧
      r.delta p.step.gone+(b+y)=p.mixChange r+2*z*b/(2*z-p.height) := by
  intro S z b T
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
  have gap := mul_nonneg zp.le (sub_nonneg.mpr hz)
  have minZ : 1/2≤z := by have := amp (s+m);change 1≤z at this;linarith only [this]
  have doseFloor := (RawHardware.funding (h:=h) kb qp qk minZ sp.le).1
  obtain ⟨init,t,tn,tu,il,iu,dm,_,_⟩ := RawHardware.fixedDyad kb doseFloor (le_refl b) room
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tn.ne'
  have ip : 0 < init := (div_pos (RawHardware.width kb).1 (by norm_num : (0:ℝ)<3)).trans_le il
  have first : init≤1 := (iu.trans (RawHardware.width kb).2.2).trans (by norm_num)
  obtain ⟨B,y,rad,sl,rp,ru,w,me,ee,fee⟩ := PilotFrontier.Frozen.receive (r.rows parts.localRows)
    ml sp zp hp hz funds.width (fun X hx=>(bounds _ hx).2) qp data.hard.le base bp dose small
    (show -(z*(z-p.height))≤2*T by linarith only [boundsT.1,gap]) (boundsT.2.trans (by linarith only [gap]))
    funds.sorted funds.paid paid rich ip (fun X hx=>first.trans (bounds _ hx).1) dm
  change (2*z-p.height)*y=T+p.height*b at sl
  have u : b+y≤z := by
    apply le_of_mul_le_mul_left (a:=2*z-p.height) _ (by linarith only [hp,hz])
    nlinarith only [boundsT.2,sl,mul_le_mul_of_nonneg_left small zp.le,mul_le_mul_of_nonneg_right hz zp.le,sq_nonneg z]
  have pack := p.linearOffer parts r (U:=U) (z:=z) (y:=y) (b:=b) (debit:=0) mp en tune bal sl B
    (by rw [sub_zero];exact me) (by rw [mul_zero,sub_zero];exact ee)
    (by change B.tree.fee≤U₀ at fee;dsimp only [U₀] at fee;linarith only [fee])
  obtain ⟨gift,ge,sh⟩ := pack
  let g : Offer p parts r (b+y) U := ⟨gift.core,by simpa only [sub_zero] using gift.mass,
    by simpa only [sub_zero] using gift.energy,gift.fee⟩
  refine ⟨y,init,rad,k+1,g,tn,tu,il,iu,dm,rp,ru,?_,sl,u,?_⟩
  · exact (congrArg (fun v : Block=>v.tree.word) ge).trans w
  · simpa only [sub_zero] using sh

end
end LogisticRenewal.PilotLedger.Snapshot
