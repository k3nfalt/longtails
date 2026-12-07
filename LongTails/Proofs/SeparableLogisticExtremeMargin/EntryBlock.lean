import LongTails.Proofs.SeparableLogisticExtremeMargin.ClockBlock

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

noncomputable def Cloud.feature (C : Cloud I p) (w : Full p) (j b : Bool) := 4*(w.sl 0 (j,b)/p.h-C.mover/2)/p.ν
noncomputable def Full.seedFinal (w : Full p) := p.g*(p.h*p.ν/8+massSum w.signals (p.win.time+1)/4)
noncomputable def Cloud.slowFinal (C : Cloud I p) (w : Full p) (j : Bool) :=
  w.signals.U p.win.time j + slotCoeff p.toBurnEnv w.signals j*(p.g*massSum w.signals (p.win.time+1)) -
  2048*p.h*p.g^2*F p.win.μ p.win.νG (C.read w p.win.time) j+4*(16*p.g)^2*w.S (p.win.time+1) j

lemma Cloud.feature_box (C : Cloud I p) (w : Full p) (j b : Bool) :
    C.feature w j b∈Set.Icc (-(1/6:ℝ)) (1/6) ∧ p.h*(C.mover/2+p.ν*C.feature w j b/4)=w.sl 0 (j,b) := by
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have ν : 0<p.ν := by linarith only [p.νbox.1]
  have e := abs_le.mp (w.signals.Xcap 0 (j,b))
  change -(_)≤w.sl 0 (j,b) ∧ w.sl 0 (j,b)≤_ at e
  have lo : -(1/256:ℝ)≤w.sl 0 (j,b)/p.h := (le_div_iff₀ hp).mpr (by linarith only [e.1])
  have hi : w.sl 0 (j,b)/p.h≤1/256 := (div_le_iff₀ hp).mpr (by linarith only [e.2])
  unfold Cloud.feature
  refine ⟨⟨(le_div_iff₀ ν).mpr ?_,(div_le_iff₀ ν).mpr ?_⟩,?_⟩
  · linarith only [lo,C.mbox.2,p.νbox.1]
  · linarith only [hi,C.mbox.1,p.νbox.1]
  · field_simp;ring

lemma Full.seedFinal_box (w : Full p) : w.seedFinal∈Set.Icc (0:ℝ) 1 := by
  have hi := w.signals.absolute (p.win.time+1) (p.win.unit_bounds.1 _ le_rfl).2
  have h0 : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have sm : 4/p.h^4096≤1 := (div_le_one (pow_pos h0 _)).mpr (by have a := pow_le_pow_right₀ h1 (show 1≤4096 by norm_num);rw [pow_one] at a;linarith only [a,p.toBurnEnv.hp])
  have cap := (mul_le_mul_of_nonneg_left p.νbox.2 (mul_nonneg h0.le p.gp.le))
  unfold Full.seedFinal
  constructor
  · positivity [p.gp,hi.1,h0,show 0≤p.ν by linarith only [p.νbox.1]]
  · nlinarith only [hi.2.1,sm,cap,(tiny_env p.toBurnEnv).2.1]

lemma Cloud.fCap (C : Cloud I p) (w : Full p) (j : Bool) : |F p.win.μ p.win.νG (C.read w p.win.time) j|≤1 := by
  have H := (controls (C.close w p.win.time le_rfl) (show p.win.μ∈Set.Icc (0:ℝ) 1 by exact ⟨by linarith only [p.win.μbox.1],by linarith only [p.win.μbox.2]⟩)
    (show p.win.νG∈Set.Icc (0:ℝ) 1 by exact ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩)).2.2 j
  rw [(rates _ _ _).1 j,←C.baseline] at H
  split at H <;> exact abs_le.mpr ⟨by linarith only [(abs_le.mp H).1,p.Bbox.1,p.Bbox.2],by linarith only [(abs_le.mp H).2,p.Bbox.1,p.Bbox.2]⟩

lemma Cloud.slowFinal_box (C : Cloud I p) (w : Full p) (j : Bool) : C.slowFinal w j∈Set.Icc (p.win.Q+33) (p.h/2^20) := by
  let T := p.win.time
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have a := (w.burnRange T (by dsimp only [T];omega)).2
  have U := a.1 j
  have F := (a.2 le_rfl).2 j
  let addSeed := slotCoeff p.toBurnEnv w.signals j*(p.g*((p.h*p.ν)*massNow w.signals T))
  have g0 := p.gp.le
  have n0 : 0≤p.ν := by linarith only [p.νbox.1]
  have weight := w.signals.absolute T (p.win.unit_bounds.1 T (by dsimp only [T];omega)).2
  have cs := (coefficient w.signals j).2.1
  have mass := (mass_rec w.signals T).2.1
  have scale := (tiny_env p.toBurnEnv).2
  have nq : p.h*p.g*p.ν≤1 := (mul_le_of_le_one_right (mul_nonneg hh.le g0) p.νbox.2).trans scale.1
  have e2 : 0≤addSeed := mul_nonneg cs.1 (mul_nonneg g0 (mul_nonneg (mul_nonneg hh.le n0) (Real.sigmoid_nonneg _)))
  have m0 := Real.sigmoid_nonneg (-(Bias w.signals T+(LongTails.Proofs.SeparableLogisticExtremeMargin.Seed.slopeVal w.signals)*massSum w.signals T))
  have mnon : 0≤massNow w.signals T := Real.sigmoid_nonneg _
  have mone : massNow w.signals T≤1 := Real.sigmoid_le_one _
  have seedCap : addSeed≤4 := by
    have q := mul_le_mul nq mone mnon (by norm_num : (0:ℝ)≤1)
    dsimp only [addSeed]
    calc _ ≤4*(p.g*(p.h*p.ν*massNow w.signals T)) := mul_le_mul_of_nonneg_right cs.2 (by positivity)
         _ ≤4 := by nlinarith only [q]
  have gz : p.h*p.g^2≤p.g := by nlinarith only [mul_le_mul_of_nonneg_right scale.1 g0]
  have cap := mul_le_mul_of_nonneg_left (C.fCap w j) (show 0≤2048*p.h*p.g^2 by positivity)
  have sa := (abs_add_le ..).trans (add_le_add (w.signals.Xcap (T+1) (j,true)) (w.signals.Xcap (T+1) (j,false)))
  have sb : |w.S (T+1) j|≤p.h/128 := by change |_+_|≤_;change |w.sl _ _ + w.sl _ _|≤_ at sa;linarith only [sa]
  have raw : |2048*p.h*p.g^2*LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F p.win.μ p.win.νG (C.read w T) j|≤1/8 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2048*p.h*p.g^2)];nlinarith only [cap,gz,scale.2]
  have endRaw : |4*(16*p.g)^2*w.S (T+1) j|≤1/8 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤4*(16*p.g)^2)];nlinarith only [mul_le_mul_of_nonneg_left sb (show 0≤4*(16*p.g)^2 by positivity),gz,scale.2,p.gp]
  have id : C.slowFinal w j=trueSlow w.signals j T+addSeed-2048*p.h*p.g^2*LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F p.win.μ p.win.νG (C.read w T) j+4*(16*p.g)^2*w.S (T+1) j := by
    unfold Cloud.slowFinal trueSlow;dsimp only [addSeed];rw [show massSum w.signals (p.win.time+1)=_ from mass];ring
  rw [id]
  have huge : (2:ℝ)^25≤p.h := (pow_le_pow_right₀ (by norm_num) (by norm_num : 25≤16384)).trans p.hlarge
  exact ⟨by linarith only [F,e2,(abs_le.mp raw).2,(abs_le.mp endRaw).1],by linarith only [U.2,seedCap,(abs_le.mp raw).1,(abs_le.mp endRaw).2,huge]⟩

noncomputable def Cloud.entryBlock (C : Cloud I p) (w : Full p) : EntryBox p :=
  ⟨fun j b => ⟨C.feature w j b,(C.feature_box w j b).1⟩,fun j => ⟨C.slowFinal w j,C.slowFinal_box w j⟩,⟨w.seedFinal,w.seedFinal_box⟩⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
