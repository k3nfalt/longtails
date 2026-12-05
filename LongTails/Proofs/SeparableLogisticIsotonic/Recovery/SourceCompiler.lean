import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.DonorExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalLeaf

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
open PilotFrontier.Frozen (stream actuals)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma Plan.lastMeasured {xs : List Site} {L F : List (Slot n a C)} (P : Plan pos L xs F)
    {s t : ℕ} (time : Timed s xs t) (old : Aligned pos s L) (m : measurable L) : measurable F := by
  induction P generalizing s with
  | done => exact m
  | more p tail ih =>
    cases time with
    | cons fst last _ rest =>
      have prior := fst ▸ old
      exact ih rest (last ▸ p.aligned prior) (p.measured prior m)

lemma nominalLog {F : List (Slot n a C)} (old : Aligned pos n F) {A : ℝ}
    (cap : Real.log (roll a 0 n)≤A^800) (X : Slot n a C) (hx : X∈F) : Real.log X.root.moment.mass≤A^800 := by
  have mem : X.block∈bins F := List.mem_map.mpr ⟨X,hx,rfl⟩
  have source := (PilotFrontier.Frozen.streamSpan a pos 0 n).1.totals.1
  have part (l : List Block) (x : Block) (mem : x∈l) : x.tree.mass≤blockMass l := by
    induction l with
    | nil => cases mem
    | cons h t ih =>
      have nn : 0≤blockMass t := List.sum_nonneg (fun u hu=>by
        obtain ⟨B,_,rfl⟩:=List.mem_map.mp hu
        exact B.mass_pos.le)
      change x.tree.mass≤h.tree.mass+blockMass t
      rcases List.mem_cons.mp mem with rfl|rest
      · linarith only [nn]
      · linarith only [ih rest,h.mass_pos]
  have sum := part (bins F) X.block mem
  rw [old.nominal,source] at sum
  rw [←X.m]
  exact (Real.log_le_log X.block.mass_pos sum).trans cap

lemma certifiedCompiler {A : ℝ} (big : 2^110≤A) : SingleCompiler A := by
  intro a N bits C R amp lo cap rp rise cells src major massLog energyLog
  let n:=N+1
  have np : 0<n := Nat.zero_lt_succ _
  have pos i : 0<a i := zero_lt_one.trans_le (amp i)
  let top := PilotFrontier.Frozen.stateHeight a pos
  have under i : top i≤a i := (PilotFrontier.Frozen.stateBounds a pos i).2
  have c1 : 1≤C := (one_le_pow₀ (show 1≤A by linarith only [big])).trans lo
  have big' : 2^20≤A := by linarith only [big]
  obtain ⟨cfg,keq,ticks⟩ := shapeConfig (n:=n) amp big lo cap rp rise cells le_rfl np
  obtain ⟨dp,dn,_,_,_,_,_⟩ := tuningRoom big cap
  have src' : tests a (fun i=>a i^2) 0 n (C-reserveCash A) := src
  obtain ⟨T,x,pay,sep,range⟩ := checkedWhole a pos np big' src'
  obtain ⟨clock,valid⟩ := physicalCalendar x
  have ready := sideConditions T _ range
  have before : @Aligned n a C pos 0 [] := ⟨rfl,by simp,by simp [separated]⟩
  have cash := allPrices pos np (by linarith only [dp]:1≤reserveCash A) src'
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using clock
  obtain ⟨F,⟨P⟩,old⟩ := time.assemble pos (fun f hf=>⟨valid f hf,ready f hf⟩)
    (by linarith only [dp]:16≤reserveCash A) (zero_lt_one.trans_le c1) amp cash le_rfl before
  have meas := P.lastMeasured time before trivial
  let tags := fundingTags a (fun i=>a i^2) top (fun i=>by linarith only [amp i]) (fun _=>rfl) big' x
    (by simpa only [span,Nat.zero_add,Nat.sub_zero] using src)
    (by simpa only [span,Nat.zero_add,Nat.sub_zero] using energyLog)
  let test (w:Fin n→ℝ) := Frozen.angular T.chronology (clockId np) (lottery a np) Draws.book w (fun i=>a i)
    (by linarith only [big]:0<A)
  let ok (y : Draws n) (d : Recovery P T.chronology y (cuts P) test) :=
    Meter T.sites cfg.ticks P d.start d.finish ∧ RecordState (pos:=pos) T.sites tags cfg.K (tinyBias A)
      (tolerance A) (newCapital A C) y.book d.finish n F
  have hardware (y : Draws n) (run : Switch.Realized (T.chronology.map (lottery a np)) (blank n) y) :
      ∃d : Recovery P T.chronology y (cuts P) test,ok y d :=
    realizePlan cfg P np x pay sep ready cash tags rfl y run
  obtain ⟨y,d,_,⟨meter,final⟩,long⟩ := registeredSelection P np big' cap c1 x pay sep under
    (P.safeMaps time before cash) old meas (nominalLog old massLog) ok hardware
  have short := meter.output time old meas
  have date := time.lastFence
  have safe := final.historical n le_rfl date
  rw [d.finish.dateIs old meas] at safe
  have ⟨B,bs,fee,ml,mu⟩ := singleProgram d.finish old final.widths major safe.paid
  have hardware := HardwareAt.output cfg.range.1 cfg.riseK time np old meas final.real final.widths
  have radius := Radii.read le_rfl date final.radii old meas F (fun _ h=>h)
  have wordEq : word (d.finish.blocks F)=B.tree.word := by rw [bs];simp [PilotFrontier.word]
  change (n:ℝ)/2≤(word (d.finish.blocks F)).length at long
  change (word (d.finish.blocks F)).length≤cfg.ticks*n at short
  rw [wordEq] at long short hardware radius
  refine ⟨B,cfg.ticks,fee,ml,mu,long,short,keq ▸ ticks,?_,radius,?_⟩
  · exact keq ▸ hardware.1
  · intro v hv;exact keq ▸ (hardware.2 v hv).1
end
end LogisticRenewal.PilotLedger.Snapshot
