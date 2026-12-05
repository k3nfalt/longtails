import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.HardStep

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
open PilotFrontier.Frozen (transfer actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

lemma Stage.risk (st : Stage K tags sites ws y g np r p) {s m : ℕ} {q h : ℝ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m) (w : Entry) (wk : f.kind=.coin w)
    (shape : w.toSpan=span s (m+1) q)
    (prob : w.p=hazard (roll a s m) (a (s+m)) q h (PilotFrontier.Frozen.stateHeight a pos (s+m)))
    (data : AtLast a (fun i=>a i^2) s m q h) (rich : A^880≤q) (mrk : marked a A s m) : Outcome st := by
  obtain ⟨date,space,_,_,bal⟩ := st.known
  obtain ⟨dp,_,bias,_,_,free,cash⟩ := tuningRoom K.big K.maxCost
  have bill : C+tolerance A+12≤newCapital A C := by linarith only [cash,free]
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have price : f.domain.q=q := congrArg Span.q dom
  have last : f.domain.stop-1=s+m := by omega
  have left : w.s=s := congrArg Span.s shape
  have right : w.stop=s+(m+1) := congrArg Span.stop shape
  have wlast : w.stop-1=s+m := by omega
  let S:=roll a s m
  let z:=a (s+m)
  let b:=demand S (2*z) h q
  let H:=p.height
  let d:=2*z-H
  let T:=transfer (r.rows p.step.gone) H
  let shift:=(T+H*b)/d
  let ν:=2*z*b/d
  let debit:=min S z/128
  have sp : 0<S := roll_pos a pos s data.nonempty
  have zp : 0<z := pos _
  have wd : w.debit a=debit := by simp [Entry.debit,Entry.S,Entry.B,left,wlast,S,z,debit]
  have dp' : 0<debit := div_pos (lt_min sp zp) (by norm_num)
  have ht : H=PilotFrontier.Frozen.stateHeight a pos (s+m) := (p.timeHeight st.state.order).trans (congrArg _ last)
  have chance : w.p*w.debit a=ν := by
    rw [wd,prob,←ht]
    exact div_mul_cancel₀ _ dp'.ne'
  have read := st.read
  simp only [stated,wk,chance] at read
  by_cases donor : w.stop∈y.donors
  · simp only [donor,ite_true,wd] at read
    obtain ⟨mem,honest⟩ := st.honest w wk
    let k:=w.cut-s
    have ws0 := honest.left
    have ws1 := honest.right
    have early : k≤m := by dsimp only [k];omega
    have cut : s+k=w.cut := by dsimp only [k];omega
    have legal : boundary sites (s+k) := cut ▸ honest.legal
    have short := honest.short
    simp only [Entry.S,left,wlast,Nat.add_sub_cancel_left] at short
    obtain ⟨parts⟩ := hardParts p st.state.order st.state.stamps dom beg data st.ready (by linarith only [dp])
    obtain ⟨den,up,low,hi,_,_,mix⟩ := st.response dom beg data
    let u:=b+shift-debit
    change r.delta p.step.gone+(b+shift)=p.mixChange r+ν at mix
    have actual : r.delta p.step.gone+u=p.mixChange r+(ν-debit) := by dsimp only [u];linarith only [mix]
    have ma : p.atom.tree.mass=z := (atSingle p (by omega)).1.trans (congrArg a last)
    have dl : debit≤z/128 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have lower : -p.atom.tree.mass/64≤ν-debit := by change 0≤ν at low; linarith only [ma,dl,low,zp]
    have upper : ν-debit≤p.atom.tree.mass/8 := by change ν≤z/8 at hi;linarith only [hi,dp',ma]
    have rate : ν-debit≤y.book p.id+tinyBias A*(p.atom.tree.mass/2) := by
      rw [read];exact le_add_of_nonneg_right (mul_nonneg bias (div_nonneg p.atom.mass_pos.le (by norm_num)))
    have est := p.forecast r y.book bal bias st.state.read st.state.widths actual lower upper rate
    have floor := p.coinClipFloor bal parts r st.state.widths w ⟨wk,dom.trans shape.symm⟩ actual
      (by rw [wd];change 0≤ν at low;linarith only [low])
    have uUp : u≤z := by change b+shift≤z at up;dsimp only [u];linarith only [up,dp']
    apply st.accept parts (by omega) u (last ▸ uUp) est floor
    intro _
    have before : s+k≤f.beginning := by omega
    have ready : Ready a pos C (reserveCash A) (span s (m+1) q) := dom ▸ st.ready
    have frozen := ready.range.prefix (show k<(span s (m+1) q).stop-(span s (m+1) q).s by dsimp [span];omega)
    change stream a pos 0 [] (s+k)=stream a pos s [] k++stream a pos 0 [] s at frozen
    have en := (st.clock.siteBounds.2 f st.member).2.2
    have pool := st.state.historical (s+k) before legal
    have paid := st.price (s+k) (by omega)
    have width := (r.savedResources frozen pool paid bill).2.1
    have qk : q≤K.K := price ▸ st.qbound
    have big : 2^30≤A := by linarith only [K.big]
    have heap := (rollBound a (fun i=>(pos i).le) (show s+m≤n by omega)).trans K.free
    obtain ⟨extra,x,rad,v,t,o,tp,tu,xl,xu,mp,mu,ramp,yl,yu,rp,ru,word,eqraw,sign,_,_⟩ :=
      p.donorHigh parts r dom beg data st.ready dp bill space.cash space.paid st.state.widths bal
        K.amp big rich mrk early short pool paid K.range.1 qk heap
    have same : extra=shift := (eq_div_iff (ne_of_gt den)).mpr ((mul_comm extra d).trans sign)
    subst extra
    refine ⟨o,?_⟩
    rw [word]
    refine ⟨?_,(r.radiiSnapshot s k before legal st.state.radii frozen).ramped x t rp ru⟩
    obtain ⟨done,len⟩ := p.donorHardware (rad:=rad) parts dom beg early legal st.state.real frozen width short st.state.widths
      K.amp K.range.1 K.riseK mrk big rich data st.ready dp qk xl xu tp mp mu ramp yl yu eqraw
    have size := r.sectionSize s k frozen
    have timePay : t+1≤K.ticks*(f.domain.stop-(s+k)) :=
      (show t+1≤K.ticks by have hh:=K.duration;omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have origin : r.rawAt a pos f.domain.s=r.rawAt a pos s := congrArg _ start
    refine ⟨done,Or.inr ⟨s+k,legal,before,Or.inl ⟨w,mem,by omega,donor,by omega⟩,?_,?_⟩⟩
    · omega
    · omega
  · simp only [donor,ite_false,sub_zero] at read
    apply st.receive dom beg data
    dsimp only
    rw [read]
    exact le_add_of_nonneg_right (mul_nonneg bias (div_nonneg zp.le (by norm_num)))

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {A C R : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}
variable {K : PhysicalSettings a n A C R} {tags : PriceTags} {sites : List Site}
variable {ws : List Entry} {y : Draws n} {g : ℕ→Finset (Fin n→ℝ)} {np : 0<n} {r : Register} {p : Page n a C pos f L}

lemma Stage.complete (st : Stage K tags sites ws y g np r p) : Outcome st := by
  have kind := st.kind
  cases kind with
  | single s q => exact st.marker rfl rfl rfl
  | low data cheap => exact st.low rfl rfl rfl data cheap
  | @quiet s m h q data high outside =>
    exact st.unmarked rfl (by simp [Site.beginning,span]) rfl data high outside
  | @risk s m h q cut ideal data high mrk =>
    exact st.risk rfl (by simp [Site.beginning,span]) _ rfl rfl rfl data high mrk

lemma ValidSite.address {top : ℕ→ℝ} {A : ℝ} {w : Entry} (valid : ValidSite a top A f)
    (tag : f.kind=.coin w) : f.domain=w.toSpan := by
  cases valid with
  | single => cases tag
  | low => cases tag
  | quiet => cases tag
  | risk => cases tag;rfl

lemma realizePlan {T : Layout a (fun i=>a i^2) (span 0 n C)} {F : List (Slot n a C)}
    (cfg : PhysicalSettings a n A C R) (P : Plan pos [] T.sites F) (np : 0<n)
    (x : Exact a (fun i=>a i^2) (PilotFrontier.Frozen.stateHeight a pos) A T)
    (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint)
    (ready : ∀f∈T.sites,Ready a pos C (reserveCash A) f.domain)
    (cash : ∀j≤n,rent (PilotFrontier.Frozen.stream a pos 0 [] j)≤C)
    (tags : PriceTags) (stamp : tags.cost=spent a A T.sites)
    (y : Draws n) (run : Switch.Realized (T.chronology.map (lottery a np)) (blank n) y) :
    let test (w:Fin n→ℝ):=Frozen.angular T.chronology (clockId np) (lottery a np) Draws.book w (fun i=>a i)
      (by linarith only [cfg.big]:0<A)
    ∃d : Recovery P T.chronology y (cuts P) test,
      Meter T.sites cfg.ticks P d.start d.finish ∧
      RecordState (pos:=pos) T.sites tags cfg.K (tinyBias A) (tolerance A) (newCapital A C) y.book d.finish n F := by
  intro test
  have cal := physicalCalendar x
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using cal.1
  have big : 2^20≤A := by linarith only [cfg.big]
  have under i := (PilotFrontier.Frozen.stateBounds a pos i).2
  have build {f : Site} {l : List (Slot n a C)} (mem : f∈T.sites) (p : Page n a C pos f l)
      (here : Located (cuts P) p) (r : Register)
      (prior : RecordState (pos:=pos) T.sites tags cfg.K (tinyBias A) (tolerance A) (newCapital A C) y.book r f.beginning l) :
      ∃v : Saved p.step.head.block,∃act,Stored p r y.book (tinyBias A) (tolerance A) (newCapital A C) v ∧
        EditReceipt p r v tags cfg.K cfg.ticks T.sites (coveredBy T.chronology y (cuts P) test) act := by
    have valid := cal.2 f mem
    have st : Stage cfg tags T.sites T.chronology y (cuts P) np r p :=
      ⟨prior,time,mem,here,ready f mem,cash,valid,siteReadout np big x pay sep pos under run f mem p.id p.time,?_,stamp⟩
    · exact st.complete
    · intro w kind
      have wh := (scheduledChoice T w).mpr ⟨f,mem,kind,valid.address kind⟩
      exact ⟨wh,exactCuts time x (fun _ h=>h) w wh⟩
  obtain ⟨finish,act,run,causes,meter,_,final⟩ := journey P time time (fun _ h=>h) (cuts P) (P.located time)
    (coveredBy T.chronology y (cuts P) test)
    (baseState T.sites tags (tuningRoom cfg.big cfg.maxCost).2.1 y.book) build
  exact ⟨⟨act,baseRegister,finish,run,causes⟩,meter,final⟩
end
end LogisticRenewal.PilotLedger.Snapshot
