import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SiteSelection

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

lemma Stage.leafWork (_s : Stage K tags sites ws y g np r p) (parts : PartitionAt p f.domain.s)
    (base : f.beginning=f.domain.s) {W : List (ℝ×ℝ)}
    (done : Finished tags a K.K f.domain.s f.domain.stop W)
    (lo : f.domain.stop-f.beginning≤W.length) (hi : W.length≤K.ticks*(f.domain.stop-f.beginning)) :
    LocalWork p parts r tags K.K K.ticks sites (alarmBy ws y g a (by linarith only [K.big]:0<A) np) W := by
  refine ⟨done,Or.inl ?_⟩
  rw [emptyLocal p parts base]
  change 0+_≤_ ∧ _≤0+_
  simpa only [Nat.zero_add] using And.intro lo hi

lemma Stage.small (s : Stage K tags sites ws y g np r p)
    (base : f.beginning=f.domain.s) (kind : f.kind=.atom) (cost : f.domain.q≤A^880)
    (size : p.atom.tree.mass≤2*a (f.domain.stop-1)) : Outcome s := by
  obtain ⟨parts⟩ := partitionLeaf p s.state.order s.state.stamps base.symm
  obtain ⟨_,space,_,_,bal⟩ := s.known
  obtain ⟨debit,_,bias,_,_,_,cash⟩ := tuningRoom K.big K.maxCost
  have dp : 0≤reserveCash A := by linarith only [debit]
  have read := s.read
  rw [stated,kind] at read
  obtain ⟨w,o,W,out,word,sl,su,up,est,floor⟩ := p.smallOffer parts r base kind s.ready
    (show f.domain.q-reserveCash A≤A^880 by linarith only [cost,dp]) K.engine size
    (show C+tolerance A+lowFee A≤newCapital A C by linarith only [cash]) dp space bal s.state.widths
    y.book bias s.state.read read.symm
  apply s.accept parts base.symm.le _ up est floor
  intro _
  refine ⟨o,?_⟩
  rw [word]
  obtain ⟨x,rat,rp,jump⟩ := K.shape K.whole (by simp)
  have lt := p.point.source.length_pos
  have ⟨hardware,lo,hi⟩ := restoredHardware (tags:=tags) K.range.1 K.amp
    (by omega : f.beginning<f.domain.stop) x rat rp jump out sl su
  refine ⟨?_,(Radii.low out).scale _⟩
  apply s.leafWork parts base (base ▸ hardware) lo
  rw [Nat.mul_comm]
  exact hi.trans (Nat.mul_le_mul_left _ (by have t:=K.duration;omega))

lemma Stage.marker (s : Stage K tags sites ws y g np r p)
    (base : f.beginning=f.domain.s) (kind : f.kind=.atom) (len : f.domain.s+1=f.domain.stop) : Outcome s := by
  obtain ⟨parts⟩ := partitionLeaf p s.state.order s.state.stamps base.symm
  obtain ⟨_,space,_,_,bal⟩ := s.known
  obtain ⟨debit,_,bias,_,_,free,cash⟩ := tuningRoom K.big K.maxCost
  have bill := parts.allowance r s.ready space.cash (show C+tolerance A+2≤newCapital A C by linarith only [cash,free])
  have qn := (localLimits s.ready).1
  let z := a (f.domain.stop-1)
  have endp : f.domain.stop=f.beginning+1 := base ▸ len.symm
  have ⟨m,h,_,τ⟩ := atSingle p endp.symm
  obtain ⟨o,d,wo,dl,yl,yu,eq,dp,du⟩ := p.markerOffer (U:=newCapital A C) parts r (emptyLocal p parts base) bal
    (p.poppedWidth r s.state.widths) m h τ (by linarith only [bill,qn,debit])
  have read := s.read
  rw [stated,kind] at read
  have exactY := eq.trans (add_zero _).symm
  have est := p.forecast r y.book bal bias s.state.read s.state.widths exactY
    (by linarith only [p.atom.mass_pos]) (by linarith only [p.atom.mass_pos])
    (by rw [read,zero_add];exact mul_nonneg bias (div_nonneg p.atom.mass_pos.le (by norm_num)))
  have floor := p.freeClipFloor bal r s.state.widths exactY le_rfl
  apply s.accept parts base.symm.le _ (by linarith only [yu,pos (f.domain.stop-1)]) est floor
  intro _
  refine ⟨o,?_⟩
  rw [wo]
  obtain ⟨hardware,size⟩ := markerHardware (d:=d) tags K.range.1 K.amp len yl yu
  refine ⟨?_,Radii.single dp du⟩
  apply s.leafWork parts base hardware
  all_goals (rw [size]; have := K.duration; simp [endp])
  all_goals omega
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

lemma Stage.zeroForecast (st : Stage K tags sites ws y g np r p) {u : ℝ} (read : y.book p.id=0)
    (eq : r.delta p.step.gone+u=p.mixChange r) :
    Forecast p r y.book (tinyBias A) (r.delta p.step.gone+u) ∧
    -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤r.delta p.step.gone+u := by
  have bal := st.known.2.2.2.2
  have bn := (tuningRoom K.big K.maxCost).2.2.1
  have exactY := eq.trans (add_zero _).symm
  exact ⟨p.forecast r y.book bal bn st.state.read st.state.widths exactY
    (by linarith only [p.atom.mass_pos]) (by linarith only [p.atom.mass_pos])
    (by rw [read,zero_add];exact mul_nonneg bn (div_nonneg p.atom.mass_pos.le (by norm_num))),
    p.freeClipFloor bal r st.state.widths exactY le_rfl⟩

lemma Stage.doseRoom (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (data : AtLast a (fun i=>a i^2) s m q h) :
    demand (roll a s m) (2*a (s+m)) h q≤seed K.K*((2:ℝ)^(K.jumps+1)-1) := by
  have dp := (tuningRoom K.big K.maxCost).1
  obtain ⟨bp,_,_,small⟩ := hardDose data (dom ▸ st.ready) dp
  have en := (st.clock.siteBounds.2 f st.member).2.2
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have cost := rollBound (k:=1) a (fun i=>(pos i).le) (show s+m+1≤n by omega)
  have singleton : roll a (s+m) 1=a (s+m) := by simp [roll]
  rw [singleton] at cost
  exact (show demand (roll a s m) (2*a (s+m)) h q≤a (s+m) by linarith only [small,bp]).trans (cost.trans K.free)

lemma Stage.low (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s) (atom : f.kind=.atom)
    (data : AtLast a (fun i=>a i^2) s m q h) (cheap : q<A^880) : Outcome st := by
  have base : f.beginning=f.domain.s := beg.trans (congrArg Span.s dom).symm
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have cost : f.domain.q=q := congrArg Span.q dom
  have last : f.domain.stop-1=s+m := by omega
  by_cases size : p.atom.tree.mass≤2*a (f.domain.stop-1)
  · exact st.small base atom (cost ▸ cheap.le) size
  have mm : p.atom.tree.mass=roll a s m+a (s+m) := by
    rw [Page.atom,p.point.source.mass,beg,stop,Nat.add_sub_cancel_left];exact Finset.sum_range_succ ..
  rw [mm,last] at size
  have long : a (s+m)<roll a s m := by linarith only [size]
  obtain ⟨parts⟩ := partitionLeaf p st.state.order st.state.stamps base.symm
  obtain ⟨_,space,_,_,bal⟩ := st.known
  obtain ⟨dp,_,_,_,_,free,cash⟩ := tuningRoom K.big K.maxCost
  have Dn : 0≤reserveCash A := by linarith only [dp]
  have ready : Ready a pos C (reserveCash A) (span s (m+1) q) := dom ▸ st.ready
  have src := ready.source
  simp only [span,Nat.add_sub_cancel_left] at src
  have one : LowLocal.eOne a=(fun i=>a i^2) := by funext i;simp [LowLocal.eOne,pulseEnergy]
  have qmin := (localLimits st.ready).1
  rw [cost] at qmin
  obtain ⟨pre⟩ := K.group s m (q-reserveCash A) data.nonempty (sub_nonneg.mpr qmin)
    (by linarith only [cheap,Dn]) (one ▸ src)
  have sq : q≤(reserveCash A)^2 := by simpa only [reserveCash,←pow_mul] using cheap.le
  have fees := parts.allowance r st.ready space.cash
    (show C+tolerance A+(lowFee A+12)≤newCapital A C by linarith only [cash])
  rw [cost] at fees
  have qk : q≤K.K := cost ▸ st.qbound
  obtain ⟨o,x,rad,j,shlo,shhi,jp,ju,xl,xu,eq,rp,ru,word,yl,yu,fixed⟩ :=
    lowCropShape p parts r dom beg atom (emptyLocal p parts base) data st.ready dp sq long K.amp bal st.state.widths
      pre (show rent (r.blocks (parts.older++p.step.rest))+q+lowFee A+12≤newCapital A C by linarith only [fees])
      free K.range.1 qk (st.doseRoom dom data)
  obtain ⟨est,floor⟩ := st.zeroForecast (by simpa only [stated,atom] using st.read) fixed
  apply st.accept parts base.symm.le _ (last ▸ yu) est floor
  intro _
  refine ⟨o,?_⟩
  rw [word]
  refine ⟨?_,((Radii.low pre.output).scale _).ramped x j rp ru⟩
  have ⟨b,rat,rr,jump⟩ := K.shape K.split (by simp)
  have ds := (hardDose data ready dp).2.2.1
  obtain ⟨done,_,lb,ub⟩ := lowCropHardware (tags:=tags) (rad:=rad) K.amp K.range.1 qk b rat rr jump pre
    data.nonempty shlo shhi xl xu jp eq ds.linear yl yu
  have timed : f.domain.stop-f.beginning=m+1 := by omega
  have transport {W : List (ℝ×ℝ)} (ok : Finished tags a K.K s (s+(m+1)) W) :
      Finished tags a K.K f.domain.s f.domain.stop W := by rw [start,stop];exact ok
  apply st.leafWork parts base (transport done)
  · exact timed.symm ▸ (show m+1≤_ by omega)
  · apply le_trans ub
    rw [timed]
    rw [Nat.mul_add,Nat.mul_one]
    have lt : K.split.steps≤K.ticks := by have t:=K.duration;omega
    have room := Nat.mul_le_mul_left m lt
    rw [Nat.mul_comm K.ticks m]
    have t := K.duration
    omega

end
end LogisticRenewal.PilotLedger.Snapshot
