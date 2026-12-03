import LongTails.Proofs.SeparableLogisticTimerScales
import LongTails.Proofs.SeparableLogisticTimerExecution
import LongTails.Proofs.SeparableLogisticWeightedHorizon

namespace LongTails.Proofs.SeparableLogisticTimerDuration

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerSchedule
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerInstance
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerParameters
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticChainMass

set_option exponentiation.threshold 8192
variable {k n : ℕ} {G : SeparableLogisticTimerFrame.Frame k} {H : ℝ}

structure Trace (S : Schedule G) (H : ℝ) : Prop where
  lower : H/(2^512*G.m^2) ≤ S.T
  upper : (S.T:ℝ)*G.m^2 ≤ H
  burn : (S.U:ℝ)*G.g^2 ≤ 256
  seed : (S.b S.U).A ∈ Set.Icc (G.clock.h*G.g/32) (G.clock.h*G.g/16)
  margins : ∀ t ≤ S.T,∀ i,score G.F (S.x t) i ∈ Set.Icc 0 G.clock.h
  low : ∀ i,score G.F (S.x S.T) i ∈ Set.Icc 0 (2*G.F.w 0)
  mean : G.clock.h/2^120 ≤ (S.b 0).A

lemma small (I : Inputs G H n) : G.g ≤ 1/2^200 := by
  let d := SeparableLogisticTimerCore.scale H
  have hpow := (SeparableLogisticTimerCore.scale_room I.horizon).2
  change 2^404*d^4 ≤ H at hpow
  have hH : 1 ≤ H := by linarith only [I.horizon]
  have hd : 2^120 ≤ d := by
    have hl : 1 ≤ 1+Real.log H := by linarith only [Real.log_nonneg hH]
    dsimp only [d,SeparableLogisticTimerCore.scale]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  have hh := (mul_le_mul_of_nonneg_right hpow (sq_nonneg G.m)).trans I.small
  have hmd : G.m*d^2 ≤ 1/2^202 := by
    apply (sq_le_sq₀ (by positivity [G.hm]) (by positivity)).mp
    nlinarith only [hh]
  rw [G.pitch,I.ratio]
  change 2^18*d*G.m ≤ _
  have hm := mul_le_mul_of_nonneg_right hd (mul_nonneg G.hm.le (show 0 ≤ d by linarith))
  nlinarith only [hmd,hm]

lemma curvature (I : Inputs G H n) : G.m^2 ≤ G.F.s ∧ G.F.s ≤ 2*G.m^2 ∧ 2^18 ≤ G.F.b*G.F.M := by
  have hg := congrArg (fun z : ℝ => z^2) G.axial
  simp only [mul_pow,Real.sq_sqrt G.F.hs.le] at hg
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/8) G.hρ.1 2
  have h₂ := pow_le_pow_left₀ (by linarith only [G.hρ.1] : 0 ≤ G.ρ) G.hρ.2 2
  have hH : 0 < H := by linarith only [I.horizon]
  have hM : 2^360 ≤ G.F.M := (show 2^360 ≤ 2^360*G.clock.h/H by rw [le_div_iff₀ hH]; linarith only [I.large]).trans I.minM
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right h₂ G.F.hs.le,hg],
    by nlinarith only [mul_le_mul_of_nonneg_right h₁ G.F.hs.le,hg,G.F.hs.le],
    by rw [I.beta]; nlinarith only [hM]⟩

lemma schedule (I : Inputs G H n) : ∃ S : Schedule G,Trace S H := by
  let F := G.F
  let h := G.clock.h
  let D := h/2^20
  let z := 1/(20*((k:ℝ)+1))
  have hp : 0 < h := by dsimp only [h]; linarith only [G.clock.huge]
  have hz : 0 < z := by dsimp only [z]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hH : 0 < H := by linarith only [I.horizon]
  obtain ⟨hscale,hsroom⟩ := SeparableLogisticTimerCore.scale_room I.horizon
  have hdp : 0 < SeparableLogisticTimerCore.scale H := by linarith
  have hw : F.w 0 ≤ h/2^40 := by
    rw [I.root,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hscale hp.le]
  have wh : 384*F.w 0 ≤ D := by dsimp only [D]; linarith only [hw,hp.le]
  have hπ (j : Fin (k+1)) : z ≤ F.π j := by change _ ≤ G.F.π j; rw [I.priors]; exact SeparableLogisticSampleCounts.floor I.count j
  have hr : 1/20 ≤ F.π 0 := by change _ ≤ G.F.π 0; rw [I.priors]; simpa using near I.count (0 : Fin (k+1))
  obtain ⟨T,x,hx,halt,hm,hup,hlo⟩ := SeparableLogisticNominalHorizon.duration F D z hD I.coef wh hz hπ G.prob I.room
    (I.beta.le) (I.discount.trans (by rw [I.beta]; norm_num)) I.units (by change _ ≤ G.F.π _; rw [I.priors]; exact far I.count)
  have hY : (x 0).Y=SeparableLogisticInitialCharge.start F D := by rw [hx]; rfl
  have mh (i : Site k) : F.m i ≤ h := by
    have hi : F.π i.1 ≤ 1 := G.prob ▸ Finset.single_le_sum (f := fun j : Site k => F.π j.1) (fun j _ => (F.hp j.1).le) (Finset.mem_univ i)
    rw [G.eff]; have hμ : 0 ≤ G.μ := by linarith only [G.hμ.1]
    have h₁ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hp.le hμ) (F.hp i.1).le) (by nlinarith only [G.unit,sq_nonneg G.a] : G.ρ^2 ≤ 1)
    exact h₁.trans ((mul_le_of_le_one_right (mul_nonneg hp.le hμ) hi).trans (mul_le_of_le_one_right hp.le (by linarith only [G.hμ.2])))
  have hsroom' : 2^400*(SeparableLogisticTimerCore.scale H)^4 ≤ H := by linarith only [hsroom,pow_nonneg hdp.le 4]
  have hlog := log_small hscale hsroom' I.large
  change Real.log h ≤ h/(2^40*SeparableLogisticTimerCore.scale H) at hlog
  have hlog' : Real.log h ≤ F.w 0 := by rwa [I.root]
  have hmar (t : ℕ) (ht : t ≤ T) (i : Site k) : score F (x t) i ∈ Set.Icc 0 h := by
    have hh := SeparableLogisticTimerCore.margins F x T D h hD hY hm mh t ht i
    exact ⟨hh.1,by linarith only [hh.2,hlog',hw,hp.le]⟩
  have hthin (i : Site k) : score F (x T) i ∈ Set.Icc 0 (2*F.w 0) :=
    SeparableLogisticHaltRange.range F x T D h (2*F.w 0) hD hY hm halt mh (by linarith only [hlog']) i
  let A := massMean F (score F (x T))
  have hA := (SeparableLogisticTimerLift.range F G.prob _ hthin).1
  change A ∈ Set.Icc 0 (2*F.w 0) at hA
  have hfloor := SeparableLogisticTimerCore.mean_floor F (x T) hr (fun i => (hthin i).1)
  change F.b^2*F.w 0/2^17 ≤ A at hfloor
  have hb : F.b=1/2^40 := I.beta
  rw [hb] at hfloor
  have hf : F.w 0/2^97 ≤ A := by linarith only [hfloor]
  have hg := small I
  have hrpos : 0 < G.ratio := by linarith only [G.hratio]
  have hpitch : G.ratio*F.w 0 = h/2^22 := by
    change G.ratio*G.F.w 0=G.clock.h/2^22
    rw [I.ratio,I.root]; field_simp [hdp.ne']
  have hcut : h/2^119 ≤ G.ratio*A := by
    nlinarith only [mul_le_mul_of_nonneg_left hf hrpos.le,hpitch]
  have hA' : G.ratio*A ∈ Set.Icc 0 (h/2^20) := by
    exact ⟨mul_nonneg hrpos.le hA.1,by nlinarith only [mul_le_mul_of_nonneg_left hA.2 hrpos.le,hpitch,hp.le]⟩
  have hgap : h*G.g/16 < G.ratio*A := by
    nlinarith only [hcut,mul_le_mul_of_nonneg_left hg hp.le,hp]
  have hs : h*G.clock.s ≤ h*G.g/16 := by rw [G.s]; nlinarith only [mul_le_mul_of_nonneg_right hg (mul_nonneg hp.le G.hg.le),mul_nonneg hp.le G.hg.le]
  obtain ⟨U,y,_,hzero,hhi,hlo',hseed,hsteps,hU⟩ := SeparableLogisticClockRun.run G.clock
    (θ := h*G.g/16) (A := G.ratio*A) hA' hs hgap
  have hStart : h*G.g/32 ≤ (y U).A := by
    have H := hseed.1; rw [G.s] at H
    nlinarith only [H,mul_le_mul_of_nonneg_right hg (mul_nonneg hp.le G.hg.le),mul_nonneg hp.le G.hg.le]
  let S : Schedule G := ⟨T,U,x,y,hm,fun t ht => (hsteps t ht).2,hzero,hhi,hlo',by
    nlinarith only [hStart,mul_nonneg hp.le G.hg.le],hU.trans (by linarith only [hA'.2,hp.le])⟩
  have hhU : (U:ℝ)*G.g^2 ≤ 256 := by
    apply le_of_mul_le_mul_left (a := h) _ hp
    have H := S.duration; change (U:ℝ)*(h*G.clock.s/256) ≤ h at H; rw [G.s] at H; linarith only [H]
  have hcore := curvature I
  have hpos : 0 < F.M := by linarith only [F.hM]
  have hM : F.M=F.w (Fin.last k) := by simp [SeparableLogisticCutEvolution.Frame.w,SeparableLogisticGeometricSites.size]
  rw [← hM] at hlo
  refine ⟨S,?_,?_,hhU,⟨hStart,hseed.2⟩,hmar,hthin,by change h/2^120 ≤ (y 0).A; rw [hzero]; linarith only [hcut,hp.le]⟩
  · change H/(2^512*G.m^2) ≤ T
    rw [div_le_iff₀ (by positivity [G.hm])]
    apply le_of_mul_le_mul_right (a := h) _ hp
    have hraw := (div_le_iff₀ (by positivity [F.hs,hpos] : 0 < 2^51*F.s*F.M)).mp hlo
    rw [hb] at hraw
    have hπd := mul_le_mul_of_nonneg_right hr hD
    have hmax := (le_div_iff₀ hH).mp I.maxM
    have hs' : F.s ≤ 2*G.m^2 := hcore.2.1
    have hmul := mul_le_mul hs' hmax (mul_nonneg hpos.le hH.le) (by positivity)
    have hfin := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg T (α := ℝ))
    have hraw' := mul_le_mul_of_nonneg_right hraw hH.le
    have hπd' := mul_le_mul_of_nonneg_right hπd hH.le
    dsimp only [D] at hraw' hπd'
    change G.F.M*H ≤ 2^364*h at hmax
    change (T:ℝ)*(F.s*(F.M*H)) ≤ _ at hfin
    nlinarith only [hraw',hπd',hfin,mul_nonneg (mul_nonneg (Nat.cast_nonneg T (α := ℝ)) (sq_nonneg G.m)) hp.le]
  · change (T:ℝ)*G.m^2 ≤ H
    apply le_of_mul_le_mul_right (a := h) _ hp
    have henergy := SeparableLogisticReservoirTrace.start_energy F D hD (x 0) hY G.prob
    have Hup : (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ h := hup.trans (by dsimp only [D] at henergy; linarith only [henergy,hw,hp.le])
    rw [hb] at Hup
    have Hlo := (div_le_iff₀ hH).mp I.minM
    change 2^360*h ≤ F.M*H at Hlo
    have hj := mul_le_mul (curvature I).1 Hlo (by positivity) F.hs.le
    have hu := mul_le_mul_of_nonneg_right Hup hH.le
    have hfin := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg T (α := ℝ))
    nlinarith only [hfin,hu,mul_nonneg (mul_nonneg (Nat.cast_nonneg T (α := ℝ)) (sq_nonneg G.m)) hp.le]

end LongTails.Proofs.SeparableLogisticTimerDuration

namespace LongTails.Proofs.SeparableLogisticTimerTube

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerStates
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerInstance
open LongTails.Proofs.SeparableLogisticTimerSchedule
open LongTails.Proofs.SeparableLogisticTimerDuration
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerSpread

variable {k n : ℕ} {G : Frame k} {H : ℝ} {S : Schedule G}

lemma rootSize (I : Inputs G H n) : G.F.w 0 ≤ G.clock.h/2^40 := by
  have hp : 0 ≤ G.clock.h := by linarith only [G.clock.huge]
  have hd := (SeparableLogisticTimerCore.scale_room I.horizon).1
  have hdp : 0 < SeparableLogisticTimerCore.scale H := by linarith
  rw [I.root,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd hp]

lemma at_clock (v : SeparableLogisticClockRun.State G.clock) (j b : Bool) :
    |spin j v.high v.low b| ≤ G.clock.h/128 := by
  unfold spin; split <;> apply abs_le.mpr <;> constructor <;>
    linarith only [v.highRange.1,v.highRange.2,v.lowRange.1,v.lowRange.2,G.clock.huge]

lemma at_W : ⟪W S,axis G.F⟫=0 := projection G _

lemma axis_at (S : Schedule G) (j : ℕ) : G.g*axial G (o S (S.T+j))=(S.b j).A := by
  rw [clock_state]; exact clock_mean G _ at_W _ _ _

lemma clock_at (S : Schedule G) (i : ℕ) (b : Bool) : |clockPos (o S i) b| ≤ G.clock.h/128 := by
  by_cases hi : i ≤ S.T
  · rw [core_state S i hi,corePt,put_read,abs_zero]; linarith only [G.clock.huge]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show S.T ≤ i by omega)
    rw [hj,clock_state,clockPt,put_read]; exact at_clock ..

lemma raw_mean (G : Frame k) (x : SeparableLogisticControlledTrace.Node G.F) (z : ℝ) :
    G.m*axial G (corePt G x z)=massMean G.F (SeparableLogisticActiveLift.score G.F x) := by
  have h := core_mean G x z
  change G.g*axial G (corePt G x z)=_ at h
  rw [G.pitch,mul_assoc] at h
  exact mul_left_cancel₀ (by linarith only [G.hratio] : G.ratio ≠ 0) h

lemma coordinate_range (I : Inputs G H n) (X : Trace S H) (i : ℕ) (_hi : i ≤ S.T+S.U) :
    (0 ≤ axial G (o S i) ∧ axial G (o S i) ≤ G.clock.h/G.m) ∧
    ‖centeredAt G (o S i)‖ ≤ P k*G.clock.h := by
  have hp : 0 ≤ G.clock.h := by linarith only [G.clock.huge]
  have coretop := SeparableLogisticTimerSpread.bound I (S.x S.T) (depth G) X.low
  change ‖W S‖ ≤ _ at coretop
  have hav : G.m*axial G (o S i) ∈ Set.Icc 0 G.clock.h := by
    by_cases h : i ≤ S.T
    · rw [core_state S i h,raw_mean]; exact (SeparableLogisticTimerLift.range G.F G.prob _ (X.margins i h)).1
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show S.T ≤ i by omega)
      rw [hj]
      have he := axis_at S j
      have ha := (S.b j).axial
      have hv : 0 ≤ axial G (o S (S.T+j)) := nonneg_of_mul_nonneg_right (he.symm ▸ ha.1) G.hg
      exact ⟨mul_nonneg G.hm.le hv,by linarith only [mul_le_mul_of_nonneg_right G.margin_le hv,he,ha.2,hp]⟩
  refine ⟨⟨nonneg_of_mul_nonneg_right hav.1 G.hm,(le_div_iff₀ G.hm).mpr (by linarith only [hav.2])⟩,?_⟩
  by_cases hi : i ≤ S.T
  · rw [core_state S i hi]; exact SeparableLogisticTimerSpread.bound I _ _ (X.margins i hi)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show S.T ≤ i by omega)
    rw [hj,clock_state,clock_top G _ at_W]
    exact coretop.trans (mul_le_mul_of_nonneg_left (by linarith only [rootSize I,hp]) (by dsimp [P]; positivity))

lemma norm (I : Inputs G H n) (X : Trace S H) (i : ℕ) (hi : i≤S.T+S.U) :
    ‖o S i‖ ≤ (G.clock.h+H+1/G.m+2)*G.clock.h := by
  have hp : 0 ≤ G.clock.h := by linarith only [G.clock.huge]
  let w := o S i
  have ha := coordinate_range I X i hi
  have h₀ : core w=centeredAt G w+axial G w • axis G.F := by rw [centeredAt,axial,sub_add_cancel]
  have hcore := norm_add_le (centeredAt G w) (axial G w • axis G.F)
  rw [← h₀,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1.1,(projected G.F G.prob).1,mul_one] at hcore
  have hx := clock_at S i true; have hy := clock_at S i false
  change |coord w 0/2| ≤ _ at hx; change |coord w 1/2| ≤ _ at hy; rw [abs_div] at hx hy; norm_num at hx hy
  have hz : |coord w 2| ≤ G.clock.h/4 := by
    change |coord (o S i) 2| ≤ _; rw [height,abs_of_nonneg (by dsimp [depth]; positivity [G.hν.1,hp])]
    dsimp only [depth]; nlinarith only [mul_le_mul_of_nonneg_left G.hν.2 hp]
  have hP := mul_le_mul_of_nonneg_right (SeparableLogisticTimerSpread.scale I).2.1 hp
  change (0 ≤ axial G w ∧ axial G w ≤ G.clock.h/G.m) ∧ ‖centeredAt G w‖ ≤ P k*G.clock.h at ha
  change ‖w‖ ≤ _
  nlinarith only [(estimates w).2.2,hcore,ha.1.2,ha.2,hx,hy,hz,hP,sq_nonneg G.clock.h,show G.clock.h/G.m=(1/G.m)*G.clock.h by ring,hp]

lemma calibrated (I : Inputs G H n) (X : Trace S H) :
    ‖helper G (seed S)‖ ≤ 3/4 ∧ 1/32 ≤ axial G (helper G (seed S)) ∧
    ∀ i ≤ S.T+S.U,G.clock.h/64 ≤ ⟪o S i,helper G (seed S)⟫ := by
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hseed : ‖centeredAt G (seed S)‖ ≤ 2*P k*G.F.w 0 := by
    change ‖centeredAt G (o S (S.T+S.U))‖ ≤ _
    rw [clock_state,clock_top G _ at_W]
    have h := SeparableLogisticTimerSpread.bound I (S.x S.T) (depth G) X.low
    change ‖W S‖ ≤ _ at h
    nlinarith only [h]
  have hA : axial G (seed S) ∈ Set.Icc (G.clock.h/32) (G.clock.h/16) := by
    have h := axis_at S S.U
    change G.g*axial G (seed S)=(S.b S.U).A at h
    constructor
    · apply le_of_mul_le_mul_left (a := G.g) _ G.hg; nlinarith only [h,X.seed.1]
    · apply le_of_mul_le_mul_left (a := G.g) _ G.hg; nlinarith only [h,X.seed.2]
  have hprod (i : ℕ) (hi : i ≤ S.T+S.U) := product I hseed (coordinate_range I X i hi).2
  obtain ⟨ha,hc,_,hn⟩ := SeparableLogisticTimerCalibrationRoom.seed G (seed S) (by linarith only [small I]) I.imbalance hA
    (clock_at S (S.T+S.U)) (hprod 0 (Nat.zero_le _)).1
  refine ⟨hn,ha.1,fun i hi => ?_⟩
  exact SeparableLogisticTimerCalibrationRoom.margin G _ _ (by linarith only [ha.1]) (coordinate_range I X i hi).1.1
    hc (clock_at S i) (hprod i hi).2 (height S i)

end LongTails.Proofs.SeparableLogisticTimerTube

namespace LongTails.Proofs.SeparableLogisticTimerMask

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerStates
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerInstance
open LongTails.Proofs.SeparableLogisticTimerSchedule
open LongTails.Proofs.SeparableLogisticTimerDuration
open LongTails.Proofs.SeparableLogisticTimerTube
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerBurnPrefix
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticClockRun
open LongTails.Proofs.SeparableLogisticClockSlice

variable {k n : ℕ} {G : Frame k} {H : ℝ} {S : Schedule G}

noncomputable def cut (G : Frame k) := G.clock.h/2^120
def fits (s p d A : ℝ) := |Real.sigmoid (-s)-p| ≤ Real.exp (-A) ∧
  |SeparableLogisticSecants.slope (-s)-d| ≤ Real.exp (-A)

lemma equal (s A : ℝ) : fits s (Real.sigmoid (-s)) (SeparableLogisticSecants.slope (-s)) A := by
  simp [fits,(Real.exp_pos _).le]

lemma cold {s A : ℝ} (h : A ≤ s) : fits s 0 0 A := by
  have h₁ := (SeparableLogisticFiring.sigmoid_neg_le_exp s).trans (Real.exp_le_exp.mpr (neg_le_neg h))
  unfold fits; simp only [sub_zero,abs_of_nonneg (Real.sigmoid_nonneg _),abs_of_pos (SeparableLogisticSecants.positive _)]
  exact ⟨h₁,(mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg (-s)])).trans h₁⟩

lemma hot {s A : ℝ} (h : s ≤ -A) : fits s 1 0 A := by
  have h₁ := SeparableLogisticFiring.sigmoid_neg_le_exp (-s); rw [neg_neg] at h₁
  have hsmall := h₁.trans (Real.exp_le_exp.mpr h)
  have he : 1-Real.sigmoid (-s)=Real.sigmoid s := by rw [Real.sigmoid_neg]; ring
  unfold fits; rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one _)),neg_sub,he,sub_zero,abs_of_pos (SeparableLogisticSecants.positive _)]
  constructor
  · exact hsmall
  · change Real.sigmoid (-s)*(1-Real.sigmoid (-s)) ≤ _; rw [he]
    exact (mul_le_of_le_one_left (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans hsmall

lemma slack (_I : Inputs G H n) : cut G ≤ G.clock.h/2^20 ∧ cut G+1 ≤ G.clock.h/64 := by
  dsimp only [cut]; constructor <;> linarith only [G.clock.huge]

lemma root_read (X : Trace S H) (i : Site k) :
    |G.ρ*⟪W S,rowVec G.F i⟫| ≤ 2*G.F.w 0 := by
  let v := corePt G (S.x S.T) (depth G)
  have hh := core_read G (S.x S.T) (depth G) i true
  rw [read_rep] at hh; simp only [corePt,put_read,add_zero,mul_zero] at hh
  change G.ρ*⟪core v,rowVec G.F i⟫=score G.F (S.x S.T) i at hh
  have hA := (SeparableLogisticTimerLift.range G.F G.prob _ X.low).1
  have hm := raw_mean G (S.x S.T) (depth G)
  change G.m*⟪core v,axis G.F⟫=_ at hm
  change |G.ρ*⟪core v-⟪core v,axis G.F⟫ • axis G.F,rowVec G.F i⟫| ≤ _
  rw [inner_sub_left,real_inner_smul_left,(projected G.F G.prob).2]
  rw [show G.ρ*(⟪core v,rowVec G.F i⟫-⟪core v,axis G.F⟫*Real.sqrt G.F.s)=
    G.ρ*⟪core v,rowVec G.F i⟫-(G.ρ*Real.sqrt G.F.s)*⟪core v,axis G.F⟫ by ring,G.axial,hh,hm]
  exact (SeparableLogisticTimerLift.range G.F G.prob _ X.low).2 i

lemma clock_rep (I : Inputs G H n) (X : Trace S H) (t : ℕ) (ht : t<S.U) (i : Site k) :
    let v := o S (S.T+(t+1))
    G.clock.h/2^20 ≤ ⟪v,row G (.inl (i,true))⟫ ∧ ⟪v,row G (.inl (i,false))⟫ ≤ -G.clock.h/2^20 := by
  let b := S.b (t+1)
  let j := orient (t+1)
  have hsum := (SeparableLogisticClockRun.mask G.clock (S.clockMove t ht)).1
  change G.clock.h/4096 ≤ b.high+b.low at hsum
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have tilt := mul_le_mul G.ha.1 hsum (by positivity) (by linarith only [G.ha.1])
  have hW := abs_le.mp (root_read X i)
  have hb : b.A ∈ Set.Icc 0 (G.clock.h/2^20) := b.axial
  have proj : G.ρ*⟪W S+(b.A/G.g) • axis G.F,rowVec G.F i⟫=G.ρ*⟪W S,rowVec G.F i⟫+b.A/G.g*G.m := by
    rw [inner_add_left,real_inner_smul_left,(projected G.F G.prob).2]
    have he := G.axial; field_simp [G.hg.ne']; nlinarith only [congrArg (fun x : ℝ => x*b.A) he]
  have hproj : b.A/G.g*G.m ≤ b.A :=
    (mul_le_mul_of_nonneg_left G.margin_le (div_nonneg hb.1 G.hg.le)).trans_eq (div_mul_cancel₀ _ G.hg.ne')
  have hpos := mul_nonneg (div_nonneg hb.1 G.hg.le) G.hm.le
  have sp : spin j b.high b.low true+spin j b.high b.low false=b.high+b.low := by cases j <;> simp [spin] ; ring
  dsimp only; rw [clock_state,read_rep,read_rep]
  change G.clock.h/2^20 ≤ G.ρ*⟪core (clockPt G (W S) b j (depth G)),rowVec G.F i⟫+
    sign true*G.a*2*(clockPos (clockPt G (W S) b j (depth G)) true+clockPos (clockPt G (W S) b j (depth G)) false) ∧ _
  simp only [clockPt,put_read]; change G.clock.h/2^20 ≤ G.ρ*⟪W S+(b.A/G.g) • axis G.F,rowVec G.F i⟫+
    sign true*G.a*2*(spin j b.high b.low true+spin j b.high b.low false) ∧
    G.ρ*⟪W S+(b.A/G.g) • axis G.F,rowVec G.F i⟫+sign false*G.a*2*(spin j b.high b.low true+spin j b.high b.low false) ≤ _
  rw [proj,sp]; norm_num [sign]; constructor <;> nlinarith only [hW.1,hW.2,rootSize I,hb.1,hb.2,tilt,hp.le,hproj,hpos]

lemma match_main (_I : Inputs G H n) (X : Trace S H) (i : ℕ) (hi : i<S.T) (r : SeparableLogisticTimerGroups.Fixed k) :
    fits ⟪o S (i+1),row G r⟫ (prob S i r) (d S i r) (cut G) := by
  rw [core_state S _ hi,prob,ite_eq_left hi]; unfold d SeparableLogisticTimerWholeGain.profile; rw [ite_eq_left hi]
  rcases r with ⟨j,b⟩|⟨j,b⟩
  · rw [core_read]; exact equal ..
  · apply cold; rw [read_move]; change cut G ≤ meanAt G (corePt G (S.x (i+1)) (depth G))+sign b*_
    rw [core_mean]; simp only [corePt,put_read,mul_zero,add_zero]
    have h := SeparableLogisticTimerLift.axial_floor G.F G.prob S.x S.T S.coreMove (i+1) hi
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith only [G.hratio]))
    rw [← S.mean]; exact X.mean

lemma match_clock (I : Inputs G H n) (X : Trace S H) (t : ℕ) (ht : t<S.U) (r : SeparableLogisticTimerGroups.Fixed k) :
    fits ⟪o S (S.T+t+1),row G r⟫ (prob S (S.T+t) r) (d S (S.T+t) r) (cut G) := by
  rw [prob,ite_eq_right (by omega),Nat.add_sub_cancel_left]; unfold d SeparableLogisticTimerWholeGain.profile; rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
  let j := orient (t+1)
  let v := S.b (t+1)
  let u := S.b t
  let z := response G.clock v.A u.high
  have hm := S.clockMove t ht
  have hpos : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hlow : v.low= -v.A-z := hm.low
  rcases r with ⟨i,b⟩|⟨b,l⟩
  · have he := clock_rep I X t ht i
    rw [Nat.add_assoc]
    cases b
    · apply hot; linarith only [he.2,(slack I).1]
    · exact cold ((slack I).1.trans he.1)
  · rw [Nat.add_assoc,clock_state,read_move]; change fits
      (meanAt G (clockPt G (W S) v j (depth G))+sign l*clockPos (clockPt G (W S) v j (depth G)) b) _ _ _
    rw [clock_mean G _ at_W,clockPt,put_read]
    by_cases h : b=j
    · subst b
      have hsum := (SeparableLogisticClockRun.mask G.clock hm).1
      change G.clock.h/4096 ≤ v.high+v.low at hsum
      have hh : G.clock.h/8192 ≤ v.high := by linarith only [hsum,v.lowRange.2,G.clock.huge]
      simp only [liveP,SeparableLogisticTimerBurnPrefix.deriv,burn,live,Sum.elim_inr,show orient (t+1)=j from rfl,ite_true]
      cases l
      · change fits (v.A+sign false*spin j v.high v.low j) 1 0 (cut G)
        apply hot; simp [sign,spin]; linarith only [v.axial.2,hh,(slack I).1,hpos.le]
      · change fits (v.A+sign true*spin j v.high v.low j) 0 0 (cut G)
        apply cold; simp [sign,spin]; linarith only [v.axial.1,hh,(slack I).1,hpos.le]
    · have low : spin j v.high v.low b=v.low := ite_eq_right h
      rw [low,hlow]
      cases l
      · change fits (v.A+sign false*(-v.A-z)) (if b=j then 1 else Real.sigmoid (-2*v.A-z))
          (if b=j then 0 else SeparableLogisticSecants.slope (-2*v.A-z)) (cut G)
        rw [ite_eq_right h,ite_eq_right h]
        convert equal (v.A+sign false*(-v.A-z)) (cut G) using 1 <;> congr 1 <;> dsimp only [sign] <;> norm_num <;> ring
      · change fits (v.A+sign true*(-v.A-z)) (if b=j then 0 else Real.sigmoid z)
          (if b=j then 0 else SeparableLogisticSecants.slope z) (cut G)
        rw [ite_eq_right h,ite_eq_right h]
        convert equal (v.A+sign true*(-v.A-z)) (cut G) using 1 <;> congr 1 <;> dsimp only [sign] <;> norm_num

end LongTails.Proofs.SeparableLogisticTimerMask

namespace LongTails.Proofs.SeparableLogisticTimerHorizon

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerInstance
open LongTails.Proofs.SeparableLogisticTimerDuration
open LongTails.Proofs.SeparableLogisticTimerSchedule
open LongTails.Proofs.SeparableLogisticTimerMask
open LongTails.Proofs.SeparableLogisticTimerOutcome
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerMajorant

set_option exponentiation.threshold 8192

lemma regular {H g : ℝ} (hH : 2^4096 ≤ H) (hs : H*g^2 ≤ 1) :
    2^76*g^2*(1+Real.log H)^3 ≤ 1 := by
  have hp : 0 < H := by linarith only [hH]
  have hy : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hp).mpr (by linarith only [Real.exp_one_lt_d9,hH])
  have hx := Real.pow_div_factorial_le_exp _ (show 0 ≤ Real.log H/2 by linarith only [hy]) 3
  have ex : Real.exp (Real.log H/2)=Real.sqrt H := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hp,Real.sq_sqrt hp.le]
  rw [ex] at hx
  norm_num at hx
  have hb : (2:ℝ)^100 ≤ Real.sqrt H := (Real.le_sqrt (by positivity) hp.le).mpr (by norm_num at hH ⊢; linarith only [hH])
  have hm := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg H)
  rw [← sq,Real.sq_sqrt hp.le] at hm
  have hcube := pow_le_pow_left₀ (show 0 ≤ 1+Real.log H by linarith only [hy])
    (show 1+Real.log H ≤ 2*Real.log H by linarith only [hy]) 3
  have ha : 2^76*(1+Real.log H)^3 ≤ H := by nlinarith only [hx,hm,hcube,Real.sqrt_nonneg H]
  nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg g),hs]

lemma large {p : Params} {H h η g : ℝ} (hH : 2^4096 ≤ H) (hh : H ≤ h) (hg : 0 < g)
    (hs : H*g^2 ≤ 1) (hlog : 2^130*Real.log (1/g^2) ≤ h)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ)) (hε : p.ε*H^2=1) (he : p.ε < Real.log 2)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^512*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨k,G,hGh,hGg,I⟩ := SeparableLogisticTimerInstance.choose hn hH hh hg hs (regular hH hs)
  subst h; subst g
  obtain ⟨S,X⟩ := schedule I
  have hgg := small I
  have gh : G.m ≤ 1 := by linarith only [G.margin_le,hgg]
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hHp : 0 < H := by linarith only [hH]
  have hburn : (S.U:ℝ)*G.m^2 ≤ 256 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G.hm.le G.margin_le 2) (Nat.cast_nonneg _)).trans X.burn
  have hm := size (show 4 ≤ G.clock.h by linarith only [G.clock.huge]) I.large G.hm gh X.upper hburn
  have hcap := hm.2.2.2.trans (mul_le_mul_of_nonneg_left G.margin_le (by linarith only [hm.1] : 0 ≤ L G.clock.h G.m))
  have hq : Real.exp (-(cut G)) ≤ 1/(2^16*(L G.clock.h G.m)^4) :=
    quiet I.horizon I.large G.hm (hGh.symm ▸ hlog)
  have hc := SeparableLogisticTimerTube.calibrated I X
  have hmask (i : ℕ) (hi : i<S.T+S.U) (r : Fixed k) :
      fits ⟪o S (i+1),row G r⟫ (prob S i r) (d S i r) (cut G) := by
    by_cases ht : i<S.T
    · exact match_main I X i ht r
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      exact match_clock I X t (by omega) r
  have heH : p.ε*H=1/H := (eq_div_iff hHp.ne').mpr (by linarith only [hε])
  have hεH : p.ε*H ≤ 1 := by rw [heH]; exact (div_le_one hHp).mpr (by linarith only [hH])
  have hε' : p.ε < 1/256 := by
    apply (mul_lt_mul_iff_left₀ hHp).mp
    linarith only [hεH,hH]
  have hfail (s w) (i : ℕ) (hi : i<S.T+S.U) (hv : ‖w-o S (i+1)‖ ≤ 1/8) : p.ε < risk G s w := by
    by_cases ht : i<S.T
    · rw [core_state S _ ht] at hv
      apply lt_of_lt_of_le _ (SeparableLogisticTimerLoss.main G S.x i (S.coreMove i ht) s w (depth G) hv)
      rw [I.beta,lt_div_iff₀ (by positivity)]
      apply (mul_lt_mul_iff_left₀ hHp).mp
      have hM := (div_le_iff₀ hHp).mp I.minM
      nlinarith only [hM,mul_le_mul_of_nonneg_right hεH hp.le,hp]
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      have ht' : t<S.U := by omega
      apply lt_of_lt_of_le (by linarith only [hε',G.hμ.1] : p.ε < G.μ/4)
        (SeparableLogisticTimerLoss.burn G s w _ hv _)
      intro j; rw [Nat.add_assoc]; exact ((clock_rep I X t ht' j).2).trans (by linarith only [G.clock.huge])
  have hstats := statistics I.count I.samples
  have hw (i : Group k) : (count k p.n i:ℝ)/p.n=weight G i := by
    cases i with
    | inl j => exact (mul_left_cancel₀ hp.ne' (I.rows j)).symm
    | inr j => exact I.calibrator.symm
  obtain ⟨P,hP⟩ := SeparableLogisticTimerShadow.witness S hgg (curvature I).2.2 hm.1 hm.2.1 hcap
    (fun i hi => (SeparableLogisticTimerTube.norm I X i hi).trans hm.2.2.1) hc.1 hc.2.1
    (fun i hi => (slack I).2.trans (hc.2.2 (i+1) hi)) hq (fun i hi j => (hmask i hi j).1)
    (fun i hi j => (hmask i hi j).2) hfail hR hγ hGh he hstats.2.1 hstats.1 hw
  have hl : ⌊H/(2^512*G.m^2)⌋₊ ≤ S.T := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ H/(2^512*G.m^2) by positivity [G.hm])).trans X.lower
  exact ⟨P,fun t ht => hP t (by omega)⟩

lemma hard {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hH : 2^4096 ≤ H) (hs : H*g^2 ≤ 1)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ)) :
    let Z := max H (2^130*Real.log (1/g^2))
    ∃ I : Instance p,∀ t ≤ ⌊H^2/(2^512*g^2*Z)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let Z := max H (2^130*Real.log (1/g^2))
  have hHp : 0 < H := by linarith only [hH]
  have hZ : H ≤ Z := le_max_left _ _
  have hZp := hHp.trans_le hZ
  by_cases hh : Z ≤ η*p.R^2
  · obtain ⟨I,hi⟩ := large hH (hZ.trans hh) hg hs ((le_max_right _ _).trans hh) hn hscale he hR hγ rfl
    refine ⟨I,fun t ht => hi t (ht.trans (Nat.floor_mono ?_))⟩
    rw [div_le_div_iff₀ (show 0 < 2^512*g^2*Z by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hZ (mul_nonneg hHp.le (sq_nonneg g))]
  have hg' : g ≤ 1/8 := by
    by_contra! hb
    have hz := mul_le_mul (show 128 ≤ H by linarith only [hH])
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) hb.le 2) (by positivity) (by linarith only [hH])
    linarith only [hz,hs]
  have hH' : 16 ≤ H := by linarith only [hH]
  have hy := Real.log_nonneg (show 1 ≤ H by linarith only [hH'])
  have hn' : 2 ≤ (p.n:ℕ) := by exact_mod_cast (show (2:ℝ) ≤ p.n by nlinarith only [hn,hy,sq_nonneg (Real.log H)])
  have hroom := SeparableLogisticTimerParameters.short_room hH' hg hg'
    hn
  obtain ⟨I,hI⟩ := SeparableLogisticShortStep.below P hg hg' hR hγ hη hH' hn' hnH hε he hscale hZ (le_of_not_ge hh) hroom
  refine ⟨I,fun t ht => hI t (ht.trans (Nat.floor_mono ?_))⟩
  apply div_le_div_of_nonneg_left (sq_nonneg H) (show 0 < 4096*g^2*Z by positivity)
  change 4096*g^2*Z ≤ 2^512*g^2*Z
  nlinarith only [mul_nonneg (sq_nonneg g) hZp.le]

end LongTails.Proofs.SeparableLogisticTimerHorizon
