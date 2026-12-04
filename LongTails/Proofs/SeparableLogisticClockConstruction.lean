import LongTails.Proofs.SeparableLogisticLiftedInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticControlledSchedule

namespace LongTails.Proofs.SeparableLogisticClockLow

open LongTails.Proofs.SeparableLogisticSecants

noncomputable def low (h P N B A z : ℝ) :=
  -A-z+h*(P*Real.sigmoid z-N*Real.sigmoid (-2*A-z)-B)

private lemma endpoints : Real.sigmoid (-16) ≤ 1/65536 ∧ 255/256 ≤ Real.sigmoid 8 ∧
    1/2^26 ≤ Real.sigmoid (-16) ∧ 1/2^14 ≤ 1-Real.sigmoid 8 := by
  have e₁ : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e₂ : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have ep (j : ℕ) : Real.exp (j:ℝ)=(Real.exp 1)^j := by simp
  have e₃ := pow_le_pow_left₀ (by norm_num) e₁ 16
  have e₄ := pow_le_pow_left₀ (Real.exp_pos _).le e₂ 16
  have e₅ := pow_le_pow_left₀ (by norm_num) e₁ 8
  have e₆ := pow_le_pow_left₀ (Real.exp_pos _).le e₂ 8
  rw [← ep] at e₃ e₄ e₅ e₆
  have he (x : ℝ) : Real.sigmoid (-x)=1/(1+Real.exp x) := by simp [Real.sigmoid_def,one_div]
  have hs : Real.sigmoid (8:ℝ)=1-1/(1+Real.exp 8) := by linarith only [he 8,Real.sigmoid_neg 8]
  rw [he 16,hs]
  have h₈ := Real.exp_pos (8:ℝ)
  have h₆ := Real.exp_pos (16:ℝ)
  norm_num1 at e₃ e₄ e₅ e₆
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨?_,?_,?_⟩
  · have hh : 1/(1+Real.exp 8) ≤ 1/256 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [sub_sub_cancel,div_le_div_iff₀ (by positivity) (by positivity)]; linarith

lemma secant {x y : ℝ} (hx : x ∈ Set.Icc (-16:ℝ) 8) (hy : y ∈ Set.Icc (-16:ℝ) 8) :
    ∃ t : ℝ,1/2^40 ≤ t ∧ Real.sigmoid x-Real.sigmoid y=t*(x-y) := by
  obtain ⟨z,hz,hz',he⟩ := SeparableLogisticSecants.secant x y
  have hl := (le_min hx.1 hy.1).trans hz
  have hu := hz'.trans (max_le hx.2 hy.2)
  have h₁ := endpoints.2.2.1.trans (Real.sigmoid_strictMono.monotone hl)
  have h₂ := endpoints.2.2.2.trans (sub_le_sub_left (Real.sigmoid_strictMono.monotone hu) 1)
  refine ⟨slope z,?_,he⟩
  have hh := mul_le_mul h₁ h₂ (by norm_num) (Real.sigmoid_nonneg _)
  change 1/2^40 ≤ Real.sigmoid z*(1-Real.sigmoid z); norm_num at hh ⊢; exact hh

lemma exists_low {h P N B A y : ℝ} (hh : 2^50 ≤ h) (hP : P ∈ Set.Icc (1/64:ℝ) (1/16))
    (hN : N ∈ Set.Icc (0:ℝ) (1/256)) (hB : B ∈ Set.Icc (1/2048:ℝ) (1/512))
    (hA : A ∈ Set.Icc 0 (h/2^20)) (hy : y ∈ Set.Icc (-h/2^18) (h/128)) :
    ∃ z ∈ Set.Icc (-16:ℝ) 8,low h P N B A z=y := by
  have hp : 0 ≤ h := by linarith
  have hPp : 0 ≤ P := by linarith [hP.1]
  have h₁ := mul_le_mul hP.2 endpoints.1 (Real.sigmoid_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hP.1 endpoints.2.1 (by norm_num) hPp
  have h₃ := mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-2*A-8)) hN.1
  have h₄ := mul_nonneg hN.1 (Real.sigmoid_nonneg (-2*A-(-16)))
  have hl : low h P N B A (-16) ≤ y := by
    dsimp only [low]
    nlinarith only [hh,hA.1,hy.1,mul_le_mul_of_nonneg_left h₁ hp,
      mul_le_mul_of_nonneg_left hB.1 hp,mul_nonneg hp h₄]
  have hu : y ≤ low h P N B A 8 := by
    dsimp only [low]
    nlinarith only [hh,hA.2,hy.2,mul_le_mul_of_nonneg_left h₂ hp,
      mul_le_mul_of_nonneg_left (h₃.trans (by simpa using hN.2)) hp,mul_le_mul_of_nonneg_left hB.2 hp]
  apply intermediate_value_Icc (by norm_num : (-16:ℝ) ≤ 8) _ ⟨hl,hu⟩
  unfold low; fun_prop

lemma expands {h P N B A x y : ℝ} (hh : 2^50 ≤ h) (hP : 1/64 ≤ P) (hN : 0 ≤ N)
    (hx : x ∈ Set.Icc (-16:ℝ) 8) (hy : y ∈ Set.Icc (-16:ℝ) 8) (hxy : y ≤ x) :
    (h/2^48)*(x-y) ≤ low h P N B A x-low h P N B A y := by
  obtain ⟨t,ht,he⟩ := secant hx hy
  have h₁ := mul_le_mul hP ht (by norm_num) (by linarith)
  have h₂ := Real.sigmoid_strictMono.monotone (show -2*A-x ≤ -2*A-y by linarith)
  have hp : 0 ≤ h := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ hp
  have h₄ := mul_le_mul_of_nonneg_right (show 1+h/2^48 ≤ h*(P*t) by nlinarith only [hh,h₃]) (sub_nonneg.mpr hxy)
  dsimp only [low]
  nlinarith only [h₄,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hN),congrArg (fun v : ℝ => h*P*v) he]

end LongTails.Proofs.SeparableLogisticClockLow

namespace LongTails.Proofs.SeparableLogisticClockSensitivity

open LongTails.Proofs.SeparableLogisticClockLow
open LongTails.Proofs.SeparableLogisticBoxInverse

noncomputable def tail (A : ℝ) := Real.exp (16-2*A)

lemma expand_abs {h P N B A x y : ℝ} (hh : 2^50 ≤ h) (hP : 1/64 ≤ P) (hN : 0 ≤ N)
    (hx : x ∈ Set.Icc (-16:ℝ) 8) (hy : y ∈ Set.Icc (-16:ℝ) 8) :
    h/2^48*|x-y| ≤ |low h P N B A x-low h P N B A y| := by
  rcases le_total y x with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (expands hh hP hN hx hy hxy).trans (le_abs_self _)
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy),abs_sub_comm (low h P N B A x)]
    exact (expands hh hP hN hy hx hxy).trans (le_abs_self _)

lemma tame {h P N B A A' y y' z z' : ℝ} (hh : 2^50 ≤ h) (hP : 1/64 ≤ P) (hN : 0 ≤ N)
    (hz : z ∈ Set.Icc (-16:ℝ) 8) (hz' : z' ∈ Set.Icc (-16:ℝ) 8)
    (he : low h P N B A z=y) (he' : low h P N B A' z'=y') :
    |z-z'| ≤ 2^48/h*|y-y'|+(2^48/h+2^49*N)*|A-A'| := by
  have h₁ := expand_abs (B := B) (A := A) hh hP hN hz hz'
  have h₂ := SeparableLogisticSecants.lipschitz Real.sigmoid SeparableLogisticSecants.slope
    Real.hasDerivAt_sigmoid (fun x => by
      rw [abs_of_pos (SeparableLogisticSecants.positive _)]
      exact (mul_le_of_le_one_right (Real.sigmoid_nonneg x) (by linarith [Real.sigmoid_nonneg x])).trans (Real.sigmoid_le_one _))
    (-2*A-z') (-2*A'-z')
  rw [show -2*A-z'-(-2*A'-z')= -(2*(A-A')) by ring,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h₂
  have h₃ : |low h P N B A z'-low h P N B A' z'| ≤ |A-A'|+h*N*(2*|A-A'|) := by
    rw [show low h P N B A z'-low h P N B A' z'= -(A-A'+h*N*(Real.sigmoid (-2*A-z')-Real.sigmoid (-2*A'-z'))) by unfold low; ring,abs_neg]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by linarith only [hh] : 0 ≤ h) hN)]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by linarith only [hh] : 0 ≤ h) hN))
  have h₄ := abs_sub_le y y' (low h P N B A z')
  rw [abs_sub_comm y' (low h P N B A z')] at h₄
  rw [he'] at h₃
  rw [he] at h₁
  have ht := h₁.trans (h₄.trans (add_le_add (le_refl _) h₃))
  have hp : 0 < h := by linarith
  apply le_of_mul_le_mul_right (a := h) _ hp
  field_simp [hp.ne']; nlinarith only [ht]

end LongTails.Proofs.SeparableLogisticClockSensitivity

namespace LongTails.Proofs.SeparableLogisticClockSlice

open LongTails.Proofs.SeparableLogisticClockLow
open LongTails.Proofs.SeparableLogisticClockSensitivity

structure Model where
  h : ℝ
  P : ℝ
  N : ℝ
  B : ℝ
  J : ℝ
  s : ℝ
  huge : 2^50 ≤ h
  positive : P ∈ Set.Icc (1/64:ℝ) (1/16)
  negative : N ∈ Set.Icc (0:ℝ) (1/256)
  active : B ∈ Set.Icc (1/2048:ℝ) (1/512)
  drift : J ∈ Set.Icc (1/256:ℝ) (1/2)
  sep : 0 < s

variable (F : Model)

noncomputable def response (A y : ℝ) : ℝ := by
  classical
  exact if h : ∃ z ∈ Set.Icc (-16:ℝ) 8,low F.h F.P F.N F.B A z=y then Classical.choose h else 0

lemma response_spec {A y : ℝ} (hA : A ∈ Set.Icc 0 (F.h/2^20))
    (hy : y ∈ Set.Icc (-F.h/2^18) (F.h/128)) :
    response F A y ∈ Set.Icc (-16:ℝ) 8 ∧ low F.h F.P F.N F.B A (response F A y)=y := by
  let h := exists_low F.huge F.positive F.negative F.active hA hy
  simpa only [response,dite_eq_left h] using Classical.choose_spec h

noncomputable def load (A y : ℝ) := F.J+4*F.P*Real.sigmoid (response F A y)+
  4*F.N*Real.sigmoid (-2*A-response F A y)

lemma load_bounds (A y : ℝ) : load F A y ∈ Set.Icc (1/256:ℝ) 1 := by
  have hp : 0 ≤ 4*F.P := by linarith [F.positive.1]
  have hn : 0 ≤ 4*F.N := by linarith [F.negative.1]
  have h₁ := Real.sigmoid_nonneg (response F A y)
  have h₂ := Real.sigmoid_nonneg (-2*A-response F A y)
  have h₃ := mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (response F A y)) hp
  have h₄ := mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-2*A-response F A y)) hn
  dsimp only [load]; constructor
  · linarith only [F.drift.1,mul_nonneg hp h₁,mul_nonneg hn h₂]
  · linarith only [F.drift.2,F.positive.2,F.negative.2,h₃,h₄]

lemma response_cont {y : ℝ} (hy : y ∈ Set.Icc (-F.h/2^18) (F.h/128)) :
    ContinuousOn (fun A => response F A y) (Set.Icc 0 (F.h/2^20)) := by
  let K : NNReal := ⟨2^48/F.h+2^49*F.N,by positivity [F.huge,F.negative.1]⟩
  apply LipschitzOnWith.continuousOn (K := K)
  apply LipschitzOnWith.of_dist_le_mul; intro x hx w hw
  obtain ⟨hz,he⟩ := response_spec F hx hy
  obtain ⟨hz',he'⟩ := response_spec F hw hy
  have h := tame F.huge F.positive.1 F.negative.1 hz hz' he he'
  change |response F x y-response F w y| ≤ (2^48/F.h+2^49*F.N)*|x-w|
  simpa only [sub_self,abs_zero,mul_zero,zero_add] using h

noncomputable def axial (A y : ℝ) := A+F.h*F.s*load F A y

lemma invert {W y : ℝ} (hW : F.h*F.s ≤ W) (hW' : W ≤ F.h/2^20)
    (hy : y ∈ Set.Icc (-F.h/2^18) (F.h/128)) :
    ∃ A ∈ Set.Icc (W-F.h*F.s) (W-F.h*F.s/256),axial F A y=W := by
  have hp : 0 < F.h := by linarith [F.huge]
  let a := W-F.h*F.s
  let b := W-F.h*F.s/256
  have pos := mul_pos hp F.sep
  have hab : a ≤ b := by dsimp only [a,b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Icc 0 (F.h/2^20) := by
    intro t ht; rcases ht with ⟨hl,hu⟩; dsimp only [a,b] at hl hu; exact ⟨by linarith,by linarith⟩
  have ha : axial F a y ≤ W := by
    dsimp only [axial,a]; linarith only [mul_le_mul_of_nonneg_left (load_bounds F a y).2 pos.le]
  have hb : W ≤ axial F b y := by
    change W ≤ W-F.h*F.s/256+_; linarith only [mul_le_mul_of_nonneg_left (load_bounds F b y).1 pos.le]
  have hc := (response_cont F hy).mono hsub
  apply intermediate_value_Icc hab _ ⟨ha,hb⟩
  dsimp only [axial,load]
  fun_prop

lemma balance {A y : ℝ} (hA : A ∈ Set.Icc 0 (F.h/2^20))
    (hy : y ∈ Set.Icc (-F.h/2^18) (F.h/128)) :
    axial F A y = (1+4*F.s)*A+4*F.s*response F A y+4*F.s*y+
      F.h*F.s*(F.J+4*F.B+8*F.N*Real.sigmoid (-2*A-response F A y)) := by
  have he := (response_spec F hA hy).2
  dsimp only [axial,load,low] at *
  nlinarith only [congrArg (fun v : ℝ => 4*F.s*v) he]

end LongTails.Proofs.SeparableLogisticClockSlice

namespace LongTails.Proofs.SeparableLogisticClockRun

open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockLow

structure State (F : Model) where
  A : ℝ
  high : ℝ
  low : ℝ
  axial : A ∈ Set.Icc 0 (F.h/2^20)
  highRange : high ∈ Set.Icc (-F.h/2^18) (F.h/128)
  lowRange : low ∈ Set.Icc (-F.h/2^19) 16

structure Move (F : Model) (v w : State F) : Prop where
  high : w.high=v.low+F.h*(F.N+F.B)
  low : w.low= -w.A-response F w.A v.high
  mean : axial F w.A v.high=v.A
  gap : w.A+F.h*F.s/256 ≤ v.A
  bound : v.A ≤ w.A+F.h*F.s

lemma advance (F : Model) (v : State F) (hh : F.h*F.s ≤ v.A) :
    ∃ w : State F,Move F v w := by
  obtain ⟨A,hA,he⟩ := invert F hh v.axial.2 v.highRange
  have hp : 0 < F.h := by linarith [F.huge]
  have hs := mul_pos hp F.sep
  have hwin : A ∈ Set.Icc 0 (F.h/2^20) := ⟨by linarith [hA.1],by linarith [hA.2,v.axial.2]⟩
  obtain ⟨hz,_⟩ := response_spec F hwin v.highRange
  let H := v.low+F.h*(F.N+F.B)
  let L := -A-response F A v.high
  have Hwin : H ∈ Set.Icc (-F.h/2^18) (F.h/128) := by
    dsimp only [H]; constructor
    · nlinarith only [mul_le_mul_of_nonneg_left F.active.1 hp.le,mul_nonneg hp.le F.negative.1,v.lowRange.1,F.huge]
    · nlinarith only [mul_le_mul_of_nonneg_left F.active.2 hp.le,mul_le_mul_of_nonneg_left F.negative.2 hp.le,v.lowRange.2,F.huge]
  have Lwin : L ∈ Set.Icc (-F.h/2^19) 16 := by
    dsimp only [L]; exact ⟨by linarith only [hwin.2,hz.2,F.huge],by linarith only [hwin.1,hz.1]⟩
  exact ⟨⟨A,H,L,hwin,Hwin,Lwin⟩,rfl,rfl,he,by dsimp; linarith only [hA.2],by dsimp; linarith only [hA.1]⟩

lemma mask (F : Model) {v w : State F} (m : Move F v w) :
    F.h/4096 ≤ w.high+w.low ∧ w.high ≤ F.h/128 := by
  rw [m.high]
  have p : 0 ≤ F.h := by linarith [F.huge]
  constructor
  · nlinarith only [v.lowRange.1,w.lowRange.1,mul_nonneg p F.negative.1,mul_le_mul_of_nonneg_left F.active.1 p,F.huge]
  · rw [← m.high]; exact w.highRange.2

lemma run (F : Model) {A θ : ℝ} (hA : A ∈ Set.Icc 0 (F.h/2^20))
    (hθ : F.h*F.s ≤ θ) (hstart : θ < A) :
    ∃ T : ℕ,∃ x : ℕ → State F,0 < T ∧ (x 0).A=A ∧ (x 0).high=0 ∧ (x 0).low=0 ∧
      (x T).A ∈ Set.Icc (θ-F.h*F.s) θ ∧ (∀ t < T,θ < (x t).A ∧ Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.h*F.s/256) ≤ A := by
  have hp : 0 < F.h := by linarith [F.huge]
  let a : State F := ⟨A,0,0,hA,⟨by linarith,by linarith⟩,⟨by linarith,by norm_num⟩⟩
  obtain ⟨T,x,hx,stop,steps,hu⟩ := SeparableLogisticFiniteTrace.stopping
    (fun v : State F => θ < v.A) (Move F) (fun v => v.A) (F.h*F.s/256) (by positivity [F.sep])
    (fun v => v.axial.1) (fun v hv => by
      obtain ⟨w,m⟩ := advance F v (hθ.trans hv.le); exact ⟨w,m,m.gap⟩) a
  have ht : 0 < T := by
    by_contra! hz
    have h : T=0 := by omega
    rw [h,hx] at stop
    exact stop hstart
  have hprev := steps (T-1) (by omega)
  rw [Nat.sub_add_cancel ht] at hprev
  refine ⟨T,x,ht,by rw [hx],by rw [hx],by rw [hx],⟨?_,le_of_not_gt stop⟩,steps,hu⟩
  linarith only [hprev.1,hprev.2.bound]

end LongTails.Proofs.SeparableLogisticClockRun
