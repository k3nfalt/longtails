import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalSplice

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier Weighted
open PilotFrontier.Frozen (transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma priceMarker {z H T : ℝ} (hp : 0<H) (ha : H≤z)
    (lo : -(z*(z-H))/32≤T) (hi : T≤z*(z-H)/4) :
    let y := T/(2*z-H)
    ∃ (B : Block) (d : ℝ), -z/32≤y ∧ y≤z/4 ∧ 1/2≤d^2 ∧ 0<d ∧ d≤1 ∧
      B.tree.word=[(z+y,d)] ∧ B.tree.mass=z+y ∧ B.tree.energy=z^2+2*z*y ∧ B.tree.fee≤2 := by
  intro y
  have zp := hp.trans_le ha
  have den : 0<2*z-H := by linarith only [zp,ha]
  have eq : y*(2*z-H)=T := div_mul_cancel₀ _ den.ne'
  have yl : -z/32≤y := (le_div_iff₀ den).mpr (by nlinarith only [lo,sq_nonneg z])
  have yu : y≤z/4 := (div_le_iff₀ den).mpr (by nlinarith only [hi,sq_nonneg z])
  let F := z^2+2*z*y
  let m := z+y
  have mp : 0<m := by dsimp [m];linarith only [yl,zp]
  have fp : 0<F := by dsimp [F];nlinarith only [mul_le_mul_of_nonneg_left yl zp.le,sq_pos_of_pos zp]
  let d := Real.sqrt (F/m^2)
  have dp : 0<d := Real.sqrt_pos.mpr (div_pos fp (sq_pos_of_pos mp))
  have rad : d^2=F/m^2 := Real.sq_sqrt (div_nonneg fp.le (sq_nonneg _))
  have ut : d^2≤1 := by rw [rad,div_le_one (sq_pos_of_pos mp)];dsimp [F,m];nlinarith only [sq_nonneg y]
  have unit : d≤1 := by nlinarith only [ut,dp]
  have low : 1/2≤d^2 := by
    rw [rad,le_div_iff₀ (sq_pos_of_pos mp)]
    have cap := pow_le_pow_left₀ mp.le (show m≤5*z/4 by dsimp [m];linarith only [yu]) 2
    dsimp only [F];nlinarith only [cap,mul_le_mul_of_nonneg_left yl zp.le,sq_nonneg z]
  have en : (m*d)^2=F := by rw [mul_pow,rad,mul_div_cancel₀ _ (sq_pos_of_pos mp).ne']
  refine ⟨lastBlock m d mp dp unit,d,yl,yu,low,dp,unit,rfl,?_,?_,?_⟩
  · change 0+m=m;ring
  · change 0+(m*d)^2=F;simpa only [zero_add] using en
  · change 0+(1/d)^2≤2
    rw [zero_add,div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos dp)];linarith only [low]

lemma Page.markerOffer (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {U : ℝ} (empty : parts.localRows=[]) (bal : p.Balance)
    (corr : PilotFrontier.Frozen.corridor (r.rows p.step.gone))
    (mass : p.atom.tree.mass=a (f.domain.stop-1)) (height : p.atom.tree.height=a (f.domain.stop-1))
    (τ : reading (pos:=pos) f=a (f.domain.stop-1)) (paid : rent (r.blocks (parts.older++p.step.rest))+2≤U) :
    let z := a (f.domain.stop-1)
    let T := transfer (r.rows p.step.gone) p.height
    let y := T/(2*z-p.height)
    ∃ (gift : Offer p parts r y U) (d : ℝ), gift.core.tree.word=[(z+y,d)] ∧
      1/2≤d^2 ∧ -z/32≤y ∧ y≤z/4 ∧ r.delta p.step.gone+y=p.mixChange r ∧ 0<d ∧ d≤1 := by
  intro z T y
  have hh : p.height≤z := bal.slope.trans height.le
  have lim := p.weightRoom r bal corr
  dsimp only at lim
  rw [mass,height] at lim
  obtain ⟨B,d,yl,yu,dl,dp,du,w,m,e,fee⟩ := priceMarker p.step.head.block.height_pos hh lim.1 lim.2
  have ms : blockMass (r.blocks parts.localRows)=0 := by rw [empty];rfl
  have es : blockEnergy (r.blocks parts.localRows)=0 := by rw [empty];rfl
  have oe := PilotFrontier.Frozen.heightWork p.atom
  rw [mass,height] at oe
  have hp : 0<p.height := p.step.head.block.height_pos
  have den : 0<2*z-p.height := by linarith only [hh,hp]
  have shift : y*(2*z-p.height)=T := div_mul_cancel₀ _ den.ne'
  refine ⟨⟨B,?_,?_,by linarith only [paid,fee]⟩,d,w,dl,yl,yu,?_,dp,du⟩
  · rw [ms,mass,zero_add];exact m
  · rw [es,oe,zero_add];change B.tree.energy=z*z+T+p.height*y
    change B.tree.energy=z^2+2*z*y at e;nlinarith only [shift,e]
  · have got := p.transferEq r bal
    exact ((congrArg (fun t=>r.delta p.step.gone+T/(2*t-p.height)) τ).symm).trans got.symm

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier Weighted
open PilotFrontier.Frozen (transfer capped capSuffix capDrift drift shrink)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma PartitionAt.price {p : Page n a C pos f L} (parts : PartitionAt p f.domain.s)
    {D : ℝ} (ready : Ready a pos C D f.domain) (stop : f.beginning<f.domain.stop) :
    rent (bins parts.localRows)≤f.domain.q-D := by
  rw [parts.inner]
  apply PilotFrontier.Frozen.streamRent
  intro j hj
  apply ready.source
  have := ready.positive
  omega

lemma PartitionAt.allowance {p : Page n a C pos f L} (parts : PartitionAt p f.domain.s)
    (r : Register) {D d U k : ℝ} (ready : Ready a pos C D f.domain)
    (old : capped (r.rows L) d) (room : C+d+k≤U) :
    rent (r.blocks (parts.older++p.step.rest))+f.domain.q+k≤U := by
  have split : L=parts.localRows++(parts.older++p.step.rest) :=
    p.step.split.trans (by rw [parts.popped,List.append_assoc])
  have legal := (congrArg r.rows split).trans (r.append ..)
  have cap := capDrift _ (capSuffix _ _ (legal ▸ old))
  unfold drift at cap;rw [r.original,parts.scope,ready.range.booked] at cap
  change rent (r.blocks (parts.older++p.step.rest))-(C-f.domain.q)≤d at cap
  linarith only [cap,room]

lemma Page.smallLow (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    (empty : parts.localRows=[]) (bal : p.Balance) (corr : PilotFrontier.Frozen.corridor (r.rows p.step.gone))
    (τ : reading (pos:=pos) f=p.atom.tree.height) (size : p.atom.tree.mass≤2*a (f.domain.stop-1))
    {U : ℝ} (restore : Block) (rm : restore.tree.mass=p.atom.tree.mass)
    (re : restore.tree.energy=p.atom.tree.energy)
    (cash : rent (r.blocks (parts.older++p.step.rest))+restore.tree.fee≤U) :
    let B := p.atom.tree.mass
    let h := p.atom.tree.height
    let T := transfer (r.rows p.step.gone) p.height
    ∃ (s : ℝ) (gift : Offer p parts r (B*s) U),
      gift.core.tree.word=restore.tree.word.map (fun x=>((1+s)*x.1,x.2)) ∧
      -(1:ℝ)/32≤s ∧ s≤1/8 ∧ B*s≤a (f.domain.stop-1) ∧
      B*h*((1+s)^2-1)-p.height*B*s=T ∧
      -B/64≤(r.delta p.step.gone+B*s)-p.mixChange r ∧ (r.delta p.step.gone+B*s)-p.mixChange r≤0 := by
  intro B h T
  have hp : 0<p.height := p.step.head.block.height_pos
  have bp : 0<B := p.atom.mass_pos
  have bounds := p.weightRoom r bal corr
  obtain ⟨s,sl,su,energy,lo,hi⟩ := MixedPilot.scaleAtom bp hp bal.slope
    (by simpa only [neg_mul] using bounds.1) bounds.2
  have rp : 0<1+s := by linarith only [sl]
  let core := shrink restore rp
  have bw : core.tree.word=restore.tree.word.map (fun x=>((1+s)*x.1,x.2)) := Seal.sw ..
  have mass : core.tree.mass=(1+s)*B := (Seal.sm ..).trans (congrArg ((1+s)*·) rm)
  have cost : core.tree.fee=restore.tree.fee := Seal.sf rp _
  have en := Seal.se (1+s) restore.tree
  change core.tree.energy=(1+s)^2*restore.tree.energy at en
  rw [re,PilotFrontier.Frozen.heightWork p.atom] at en
  change core.tree.energy=(1+s)^2*(h*B) at en
  change B*h*((1+s)^2-1)-p.height*B*s=T at energy
  have credit := p.transferEq r bal
  have calcY : p.mixChange r=r.delta p.step.gone+T/(2*h-p.height) :=
    credit.trans (congrArg (fun t=>r.delta p.step.gone+T/(2*t-p.height)) τ)
  have m0 : blockMass (r.blocks parts.localRows)=0 := by rw [empty];rfl
  have e0 : blockEnergy (r.blocks parts.localRows)=0 := by rw [empty];rfl
  refine ⟨s,⟨core,?_,?_,cost ▸ cash⟩,bw,sl,su,?_,energy,?_,?_⟩
  · rw [m0,zero_add];change core.tree.mass=B+B*s; rw [mass];ring
  · rw [e0,zero_add,PilotFrontier.Frozen.heightWork p.atom]
    change core.tree.energy=h*B+T+p.height*(B*s);nlinarith only [en,energy]
  · change B≤2*a (f.domain.stop-1) at size
    nlinarith only [size,mul_le_mul_of_nonneg_left su bp.le,pos (f.domain.stop-1)]
  · rw [calcY];change T/(2*h-p.height)-B*s≤B/64 at hi;linarith only [hi]
  · rw [calcY];change 0≤T/(2*h-p.height)-B*s at lo;linarith only [lo]

end
end LogisticRenewal.PilotLedger.Snapshot
