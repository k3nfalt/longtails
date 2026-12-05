import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LeafExecution

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
open PilotFrontier.Frozen (transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

lemma Stage.response (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (data : AtLast a (fun i=>a i^2) s m q h) :
    let S:=roll a s m
    let z:=a (s+m)
    let b:=demand S (2*z) h q
    let H:=p.height
    let T:=transfer (r.rows p.step.gone) H
    let d:=2*z-H
    let shift:=(T+H*b)/d
    let charge:=2*z*b/d
    let neutral:=T/d
    0<d ∧ b+shift≤z ∧ 0≤charge ∧ charge≤z/8 ∧ neutral≤z ∧
      r.delta p.step.gone+neutral=p.mixChange r ∧
      r.delta p.step.gone+(b+shift)=p.mixChange r+charge := by
  intro S z b H T d shift charge neutral
  obtain ⟨_,_,_,_,bal⟩ := st.known
  have last : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have date : f.domain.stop-1=s+m := by omega
  obtain ⟨ma,ht,_,tau⟩ := atSingle p (by omega)
  rw [date] at ma ht tau
  have hp : 0<H := p.step.head.block.height_pos
  have hz : H≤z := bal.slope.trans ht.le
  have zp : 0<z := pos _
  have dn : 0<d := by dsimp only [d];linarith only [hz,zp]
  have dp := (tuningRoom K.big K.maxCost).1
  obtain ⟨bp,_,_,small⟩ := hardDose data (dom ▸ st.ready) dp
  change 32*b≤z at small
  have room := p.weightRoom r bal (p.poppedWidth r st.state.widths)
  dsimp only at room
  rw [ma,ht] at room
  change -(z*(z-H))/32≤T ∧ T≤z*(z-H)/4 at room
  have ⟨_,up,low,cost⟩ := splitResponse zp hp hz bp.le room.1 room.2
  have neutralUp : neutral≤z/4 := (div_le_iff₀ dn).mpr (by dsimp only [d];nlinarith only [room.2,sq_nonneg z])
  have tr := p.transferEq r bal
  dsimp only at tr
  have neutralEq : p.mixChange r=r.delta p.step.gone+neutral := tr.trans (congrArg (fun t=>r.delta p.step.gone+T/(2*t-H)) tau)
  have sum : b+shift=neutral+charge := by
    dsimp only [shift,neutral,charge]
    field_simp [dn.ne']
    dsimp only [d];ring
  refine ⟨dn,?_,low,?_,up,neutralEq.symm,?_⟩
  · rw [sum];change charge≤2*b at cost;linarith only [neutralUp,cost,small,zp]
  · change charge≤2*b at cost;linarith only [cost,small,zp]
  · rw [sum,neutralEq,add_assoc]

lemma Stage.fastWork (_st : Stage K tags sites ws y g np r p) (parts : PartitionAt p f.domain.s)
    {W : List (ℝ×ℝ)} {j : ℕ} (done : Finished tags a K.K f.domain.s f.domain.stop W)
    (rows : W.length=r.liveSize parts.localRows+j+1) (early : j≤K.jumps+1)
    (dt : f.domain.stop-f.beginning=1) :
    LocalWork p parts r tags K.K K.ticks sites (alarmBy ws y g a (by linarith only [K.big]:0<A) np) W := by
  refine ⟨done,Or.inl ?_⟩
  rw [rows,dt,Nat.mul_one]
  have t:=K.duration;omega

lemma Stage.crop (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m) (quiet : f.kind=.step)
    (data : AtLast a (fun i=>a i^2) s m q h) (long : A^330*a (s+m)≤roll a s m) : Outcome st := by
  obtain ⟨date,space,_,_,bal⟩ := st.known
  obtain ⟨dp,_,_,_,_,free,cash⟩ := tuningRoom K.big K.maxCost
  obtain ⟨parts⟩ := hardParts p st.state.order st.state.stamps dom beg data st.ready (by linarith only [dp])
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have cost : f.domain.q=q := congrArg Span.q dom
  have last : f.domain.stop-1=s+m := by omega
  obtain ⟨_,_,_,_,uUp,fixed,_⟩ := st.response dom beg data
  obtain ⟨est,floor⟩ := st.zeroForecast (by simpa only [stated,quiet] using st.read) fixed
  apply st.accept parts (by omega) _ (last ▸ uUp) est floor
  intro localPrice
  have zle : a (s+m)≤A^330*a (s+m) := le_mul_of_one_le_left (pos _).le (one_le_pow₀ (by linarith only [K.big]))
  have qk : q≤K.K := cost ▸ st.qbound
  obtain ⟨x,rad,t,o,factor,unit,tp,tu,xl,xu,dm,rp,ru,word,yl,yu,_⟩ :=
    p.highCrop parts r dom beg (zle.trans long) data st.ready dp
      (show C+tolerance A+12≤newCapital A C by linarith only [cash,free]) space.cash space.paid
      (cost ▸ localPrice) st.state.widths bal K.amp K.range.1 qk (st.doseRoom dom data)
  refine ⟨o,?_⟩
  rw [word]
  have ok := p.radiiParts parts st.state.order st.state.stamps date st.state.radii
  refine ⟨?_,(ok.2.scale _).ramped x t rp ru⟩
  obtain ⟨done,len⟩ := p.cropHardware (rad:=rad) parts date st.member st.state.order st.state.stamps st.state.real
    st.tag K.amp K.range.1 K.riseK dom beg quiet long data st.ready dp st.state.widths qk xl xu tp dm yl yu factor unit
  exact st.fastWork parts done len tu (by omega)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
open PilotFrontier.Frozen (transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

lemma Stage.receive (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (data : AtLast a (fun i=>a i^2) s m q h)
    (drift : let z:=a (s+m); let b:=demand (roll a s m) (2*z) h q
             2*z*b/(2*z-p.height)≤y.book p.id+tinyBias A*(z/2)) : Outcome st := by
  obtain ⟨date,space,_,_,bal⟩ := st.known
  obtain ⟨dp,_,bias,_,_,free,cash⟩ := tuningRoom K.big K.maxCost
  obtain ⟨parts⟩ := hardParts p st.state.order st.state.stamps dom beg data st.ready (by linarith only [dp])
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have price : f.domain.q=q := congrArg Span.q dom
  have last : f.domain.stop-1=s+m := by omega
  let z:=a (s+m)
  let b:=demand (roll a s m) (2*z) h q
  let d:=2*z-p.height
  let T:=transfer (r.rows p.step.gone) p.height
  let shift:=(T+p.height*b)/d
  let ν:=2*z*b/d
  obtain ⟨den,up,low,hi,_,_,actual⟩ := st.response dom beg data
  have ma := (atSingle p (by omega)).1.trans (congrArg a last)
  have ml : -p.atom.tree.mass/64≤ν := by linarith only [low,p.atom.mass_pos]
  have mh : ν≤p.atom.tree.mass/8 := ma.symm ▸ hi
  have md : ν≤y.book p.id+tinyBias A*(p.atom.tree.mass/2) := by rw [ma];exact drift
  have fore := p.forecast r y.book bal bias st.state.read st.state.widths actual ml mh md
  have floor := p.freeClipFloor bal r st.state.widths actual low
  apply st.accept parts (by omega) (b+shift) (last ▸ up) fore floor
  intro localPrice
  have qk : q≤K.K := price ▸ st.qbound
  obtain ⟨extra,x,rad,t,o,tp,tu,xl,xu,dm,rp,ru,word,sign,small,_⟩ :=
    p.receiveHigh parts r dom beg data st.ready dp
      (show C+tolerance A+12≤newCapital A C by linarith only [cash,free]) space.cash space.paid
      (price ▸ localPrice) st.state.widths bal K.amp K.range.1 qk (st.doseRoom dom data)
  have same : extra=shift := (eq_div_iff (ne_of_gt den)).mpr ((mul_comm extra d).trans sign)
  subst extra
  refine ⟨o,?_⟩
  rw [word]
  have rs := (p.radiiParts parts st.state.order st.state.stamps date st.state.radii).2
  refine ⟨?_,rs.ramped x t rp ru⟩
  obtain ⟨done,len⟩ := p.receiveHardware (rad:=rad) parts date st.state.order st.state.stamps st.state.real
    dom beg data st.ready bal st.state.widths dp K.amp K.range.1 K.riseK qk tp xl xu dm sign small
  exact st.fastWork parts done len tu (by omega)

lemma Stage.unmarked (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m) (quiet : f.kind=.step)
    (data : AtLast a (fun i=>a i^2) s m q h) (rich : A^880≤q) (outside : ¬marked a A s m) : Outcome st := by
  by_cases far : A^330*a (s+m)≤roll a s m
  · exact st.crop dom beg quiet data far
  have early : A^32*roll a s m≤a (s+m) := le_of_not_ge (fun bad=>outside ⟨bad,le_of_not_ge far⟩)
  have bal := st.known.2.2.2.2
  have dp := (tuningRoom K.big K.maxCost).1
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have last : f.domain.stop-1=s+m := by omega
  have ht := (atSingle p (by omega)).2.1.trans (congrArg a last)
  obtain ⟨bp,_,dose,_⟩ := hardDose data (dom ▸ st.ready) dp
  have big : 2^20≤A := by linarith only [K.big]
  have premium := premia big (pos (s+m)) p.step.head.block.height_pos (bal.slope.trans ht.le) rich early bp dose
  apply st.receive dom beg data
  have read : y.book p.id=0 := by simpa only [stated,quiet] using st.read
  dsimp only
  rw [read,zero_add];exact premium.2.1

end
end LogisticRenewal.PilotLedger.Snapshot
