import LongTails.Proofs.SeparableLogisticExtremeMargin.MatchedSeed

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
variable {k : ℕ} {F : Model k} {I : Type} [Fintype I]
variable {p : Shell (centerSpace F)} {B : BulkFrame I p} {D : MainData F B} {a : Anchor p} {w : Full p}

lemma Matched.slot_formula (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time+1) (j b : Bool) :
    w.sl t (j,b)=fast B.machine (B.interface w) (B.datum w) p.win.time j t b := by
  unfold Full.sl;rw [z.slots]
  change fast _ _ _ _ _ (clamp (p.win.time+1) t).val _=_
  rw [clamp_val ht]

lemma Matched.score_formula (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) (j b : Bool) :
    raw (B.datum w j t).U B.machine.s (fast B.machine (B.interface w) (B.datum w) p.win.time j t) b =
    Cslow B w t j+w.sl t (j,b) := by
  unfold raw
  rw [←z.slot_formula t (by omega) j true,←z.slot_formula t (by omega) j false,←z.slot_formula t (by omega) j b,
    (z.burn_read t ht).2 j]
  change trueSlow w.signals j (min t p.win.time)+_+_=_
  rw [min_eq_left ht];rfl

lemma Matched.regular (z : Matched D a w) (t : ℕ) (j : Bool)
    (hot : t<p.win.time ∨ j=true ∧ t=p.win.time) :
    (∀ b, w.sl (t+1) (j,b)=w.sl t (j,b)+p.h*(B.mover*Real.sigmoid (-(Cslow B w t j+w.sl t (j,b)))+
      LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F p.win.μ p.win.νG (B.read w t) j)+(w.shape (j,b)/2)*(p.h*p.ν*massNow w.signals t)) ∧
    ∃ b,-(Cslow B w t j+w.sl t (j,b))∈Set.Icc (-16:ℝ) 8 := by
  have ht : t≤p.win.time := by rcases hot with h|⟨_,h⟩ <;> omega
  have hh : live p t j = true := by
    apply decide_eq_true;rcases hot with h|⟨e,_⟩
    · exact Or.inl h.ne
    · exact Or.inr e
  have R := regular_step B.machine (B.interface w) (B.datum w) p.win.time t j hot
  dsimp only at R
  constructor
  · intro b
    have e := R.1 b
    rw [z.score_formula t ht j b,←z.slot_formula t (by omega) j b,←z.slot_formula (t+1) (by omega) j b] at e
    have k : (B.datum w j t).e b=biasKick p.toBurnEnv (B.read w t) p.win.μ p.win.νG w.signals true j b t := by
      change B.kick w (min t p.win.time) j b=_
      rw [min_eq_left ht];unfold Cloud.kick;rw [hh]
    rw [←e,k]
    change w.sl _ _+p.h*(B.mover*_-p.B)+_=_
    rw [B.baseline]
    exact unroll p.toBurnEnv (B.read w t) p.win.μ p.win.νG w.signals j b t true B.mover _ _
  · obtain ⟨b,H⟩ := R.2.2
    exact ⟨b,by rwa [z.score_formula t ht j b] at H⟩

lemma Matched.slot_succ (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) (j b : Bool) :
    w.sl (t+1) (j,b)=w.sl t (j,b)+p.h*(B.mover*Real.sigmoid (-(Cslow B w t j+w.sl t (j,b)))+
      LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F p.win.μ p.win.νG (B.read w t) j)+(w.shape (j,b)/2)*(p.h*p.ν*massNow w.signals t) := by
  by_cases hot : t<p.win.time ∨ j=true ∧ t=p.win.time
  · exact (z.regular t j hot).1 b
  have T : t=p.win.time := by omega
  have J : j=false := by cases j <;> simp_all
  subst t;subst j
  have e := (cold_step B.machine (B.interface w) (B.datum w) p.win.time).2.2 b
  have r := z.score_formula p.win.time le_rfl false b
  change raw (trueSlow w.signals false (min p.win.time p.win.time)) _ _ _=_ at r
  rw [min_self] at r
  rw [show (B.interface w).U=trueSlow w.signals false p.win.time by rfl,r,←z.slot_formula _ (by omega) false b,
    ←z.slot_formula _ (by omega) false b] at e
  rw [←e]
  have k : (B.interface w).kick b=biasKick p.toBurnEnv (B.read w p.win.time) p.win.μ p.win.νG w.signals false false b p.win.time := by
    change B.kick w p.win.time false b=_
    simp [Cloud.kick,live]
  rw [k]
  have H := unroll p.toBurnEnv (B.read w p.win.time) p.win.μ p.win.νG w.signals false b p.win.time false B.mover
    (Real.sigmoid (-(Cslow B w p.win.time false+w.sl p.win.time (false,b)))) (w.sl p.win.time (false,b))
  change w.sl _ _+p.h*B.mover*_+_=_
  simpa only [Bool.false_eq_true,ite_false,sub_zero,mul_assoc,Full.signals] using H

lemma Matched.slow_succ (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) (j : Bool) :
    Cslow B w (t+1) j=Cslow B w t j+(16*p.g)^2*p.h*(4*B.mover)*
      (Real.sigmoid (-(Cslow B w t j+w.sl t (j,true)))+Real.sigmoid (-(Cslow B w t j+w.sl t (j,false))))+
      2*p.g*(p.h*p.ν*massNow w.signals t) := by
  let U := Cslow B w t j
  change Cslow B w (t+1) j=U+_*((Real.sigmoid (-(U+_)))+_)+_
  unfold Cslow Full.S
  rw [B.slot_succ,(mass_rec w.signals t).2.1,z.slot_succ t ht j true,z.slot_succ t ht j false]
  dsimp only [U,Cslow,Full.S,slotCoeff,Full.signals]
  ring

lemma Matched.slot_exit (z : Matched D a w) (j b : Bool) :
    w.sl (p.win.time+1) (j,b)=32*(sample w.core.1.out 0).2 j := by
  rw [z.slot_formula _ le_rfl,fast_end];rfl

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
