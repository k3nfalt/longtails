import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.DurationLedger
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PriceDecision
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RestoredOffer

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier MixedPilot Motif
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma massOfMember {w : List (ℝ×ℝ)} (nn : ∀p∈w,0≤p.1) {p : ℝ×ℝ} (mem:p∈w) :
    p.1≤firstMoment w := by
  induction w with
  | nil => simp at mem
  | cons h w ih =>
    have tail : ∀v∈w,0≤v.1 := fun v hv=>nn v (List.mem_cons_of_mem _ hv)
    have total : 0≤firstMoment w := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
      exact tail _ hu
    rcases List.mem_cons.mp mem with rfl|inside
    · exact le_add_of_nonneg_right total
    · exact (ih tail inside).trans (le_add_of_nonneg_left (nn _ List.mem_cons_self))

lemma Register.pulseBounds (r : Register) {L : List (Slot n a C)} {t : ℕ} (old : Aligned pos t L)
    (good : sound r L) {b : ℝ} (bp : 0≤b) (bounds : ∀v∈word (r.blocks L),b≤v.1) :
    ∀v∈word (r.blocks L), b≤v.1 ∧ v.1≤5/4*roll a 0 t := by
  intro v hv
  refine ⟨bounds v hv,?_⟩
  have p:=massOfMember (fun u hu=>bp.trans (bounds u hu)) hv
  rw [(PilotFrontier.Frozen.wordMoments _).1] at p
  have cash := (PilotFrontier.Frozen.massBounds (r.rows L) (r.width L good)).2
  change 4*blockMass (r.blocks L)≤5*blockMass _ at cash
  rw [r.original,old.nominal,(PilotFrontier.Frozen.streamSpan a pos 0 t).1.totals.1] at cash
  linarith only [p,cash]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Switch PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma registeredHardware {top : ℕ→ℝ} {A : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} {F : List (Slot n a C)}
    (tags : PriceTags) {b : ℝ} (bp : 0≤b) (K : ℕ) (P : Plan pos [] T.sites F) (np : 0<n) (big : 2^20≤A) (cap : C≤2^85*A^894)
    (c1 : 1≤C) (x : Exact a (fun i=>a i^2) top A T)
    (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint) (under : ∀i,top i≤a i)
    (prices : ∀j,∀w∈P.tests j,(∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C)
    (aligned : Aligned pos n F) (meas : measurable F)
    (logs : ∀X∈F,Real.log X.root.moment.mass≤A^800) :
    let move := lottery a np
    let test (w : Fin n→ℝ) := Frozen.angular T.chronology (clockId np) move Draws.book w (fun i=>a i)
      (by linarith only [big] : 0<A)
    (∀y,Realized (T.chronology.map move) (blank n) y →
      ∃ d : Recovery P T.chronology y (cuts P) test, RawJournal T.sites tags b P d.start d.finish ∧
        Meter T.sites K P d.start d.finish ∧ sound d.finish F) →
    ∃y,∃d : Recovery P T.chronology y (cuts P) test,
      Realized (T.chronology.map move) (blank n) y ∧
      (n:ℝ)/2≤(word (d.finish.blocks F)).length ∧
      (word (d.finish.blocks F)).length≤K*n ∧
      ∀v∈word (d.finish.blocks F),7/8*b≤v.1 ∧ v.1≤5/4*Motif.roll a 0 n := by
  intro move test details
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using (physicalCalendar x).1
  obtain ⟨y,d,hy,⟨raw,duration,good⟩,lower⟩:=registeredSelection P np big cap c1 x pay sep under
    prices aligned meas logs (fun y d=>RawJournal T.sites tags b P d.start d.finish ∧
      Meter T.sites K P d.start d.finish ∧ sound d.finish F) details
  exact ⟨y,d,hy,lower,duration.output time aligned meas,d.finish.pulseBounds aligned good
    (by positivity) (raw.output time bp aligned meas)⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def reserveCash (A : ℝ) := A^440
def tolerance (A : ℝ) := A^440/4
def tinyBias (A : ℝ) := 2^15/A^456
def lowFee (A : ℝ) := 2^83*A^440+2
def newCapital (A C : ℝ) := C+2^85*A^440+1024

lemma tuningRoom {A C : ℝ} (big : 2^110≤A) (price : C≤2^85*A^894) :
    2^40≤reserveCash A ∧ 0≤tolerance A ∧ 0≤tinyBias A ∧
      A^440/16≤reserveCash A-tinyBias A*C ∧ A^440/16≤tolerance A-tinyBias A*C ∧
      0≤lowFee A ∧ C+tolerance A+lowFee A+520≤newCapital A C := by
  have large := (pow_le_pow_right₀ (show 1≤A by linarith only [big]) (show 1≤440 by decide))
  simp only [pow_one] at large
  have cap := biasRoom big price
  have nn := pow_nonneg (show 0≤A by linarith only [big]) 440
  dsimp only [reserveCash,tolerance,tinyBias,lowFee,newCapital]
  refine ⟨by linarith only [large,big],by positivity,by positivity,?_,?_,by positivity,?_⟩
  all_goals linarith only [cap,nn]

lemma localLimits {D : ℝ} (ready : Ready a pos C D f.domain) :
    D≤f.domain.q ∧ f.domain.q≤C := by
  have npos := ready.positive
  have low := ready.source 0 (by omega) (fun _=>1) (fun _=>zero_lt_one) monotone_const
  have nn (l : List Block) : 0≤rent l := by
    induction l with
    | nil => rfl
    | cons A l ih => exact add_nonneg ih (div_nonneg (sq_nonneg _) A.energy_pos.le)
  have booked := (nn _).trans_eq ready.range.booked
  exact ⟨by simpa using low,by linarith only [booked]⟩

lemma rollBound (a : ℕ→ℝ) (nonnegative : ∀i,0≤a i) {s k n : ℕ} (valid : s+k≤n) :
    roll a s k≤roll a 0 n := by
  have full := roll_mono a nonnegative 0 valid
  rw [roll_add,Nat.zero_add] at full
  have nn : 0≤roll a 0 s := Finset.sum_nonneg (fun i _=>nonnegative _)
  linarith only [nn,full]

lemma rootRoom (p : Page n a C pos f L) (old : Aligned pos f.beginning L) {t : ℕ}
    (endp : f.domain.stop≤t) : p.step.head.block.tree.mass≤roll a 0 t := by
  obtain ⟨s,k,date,seg⟩ := p.rootSlice old
  rw [seg.mass];exact rollBound a (fun i=>(pos i).le) (date.le.trans endp)

lemma clampRoom {C R K M Y : ℝ} {J : ℕ} (c1 : 1≤C) (mpos : 0<M)
    (room : M≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    (M+min 0 Y)/(2*max C (2*(R+1)))≤RawHardware.seed K*((2:ℝ)^(J+1)-1) := by
  have big : 1≤max C (2*(R+1)) := c1.trans (le_max_left ..)
  apply le_trans _ room
  rw [div_le_iff₀ (by linarith only [big] : 0<2*max C (2*(R+1)))]
  nlinarith only [min_le_left (0:ℝ) Y,mul_le_mul_of_nonneg_left big mpos.le,mpos.le]

lemma Page.localRegular (p : Page n a C pos f L) (old : Aligned pos f.beginning L)
    (cash : ∀j≤n,rent (PilotFrontier.Frozen.stream a pos 0 [] j)≤C) :
    rent (bins L)≤C ∧ rent (bins p.after)≤C ∧ p.Balance := by
  have time := p.time
  have fin := p.id.isLt
  have lt := p.point.source.length_pos
  rw [old.nominal,(p.aligned old).nominal]
  exact ⟨cash _ (by omega),cash _ (by omega),p.balance (old.nominal ▸ (PilotFrontier.Frozen.streamSpan ..).2)⟩

end
end LogisticRenewal.PilotLedger.Snapshot
