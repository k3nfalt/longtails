import LongTails.Proofs.BrightnessFirstFitConvergence
import LongTails.Proofs.BrightnessFirstFitExecution
import LongTails.Proofs.BrightnessLogarithmicScale
import LongTails.Proofs.BrightnessRotationHorizon

open Filter Asymptotics MeasureTheory OracleTemplate
open scoped Topology RealInnerProductSpace

namespace LongTails.Proofs.BrightnessRandomSeparation

open LongTails.Setups
open BrightnessRotationRaw (Cohort window)
open ManySampleConvolutionalPerceptron (Space)
open BrightnessScaledTwoTap (scales Fitted)
open BrightnessNativeInitialization (matched ae_region ae_native_clearance)
open BrightnessRotationHorizon (eventual_prefix log_power_small)
open LongTails.Algorithms.BrightnessScaledTwoTap (algorithm)

lemma log_budget (a C : ℝ) {N : ℝ → ℕ} (h : ∀ᶠ R in atTop, (N R : ℝ) ≤ C * Real.log R)
    (hC : 0 < C) (m : ℕ) : ∀ᶠ R in atTop, m*N R ≤ window a R := by
  have hbound := ((log_power_small (a+1)).const_mul_left ((m : ℝ)*C)).bound zero_lt_one
  filter_upwards [hbound,h,Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℝ)] with R hb hN hl hR
  have hp := Real.rpow_pos_of_pos hl (a+1)
  have hm : 0 ≤ (m:ℝ)*C := mul_nonneg (Nat.cast_nonneg m) hC.le
  change ‖(m:ℝ)*C*(Real.log R)^(a+1)‖ ≤ 1*‖R‖ at hb
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hm hp.le),Real.norm_eq_abs,abs_of_pos hR,
    one_mul,Real.rpow_add_one hl.ne'] at hb
  apply Nat.le_floor
  rw [Nat.cast_mul,le_div_iff₀ (Real.rpow_pos_of_pos hl a)]
  nlinarith only [hb,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg m)) (Real.rpow_pos_of_pos hl a).le]

lemma ae_eventually_valid (X : Cohort) (hX : X.Regular) (a : ℝ) (ha : 1 < a) :
    ∀ᵐ s ∂X.law, ∀ᶠ R : ℝ in atTop, BrightnessRotationRaw.spec.valid ⟨X,s,a,R⟩ := by
  filter_upwards [ae_region X,ae_native_clearance X hX ha] with s hreg hclear
  obtain ⟨c,hc,hk⟩ := hclear
  filter_upwards [eventual_prefix X hX s hreg a ha hc hk] with R hr
  exact ⟨hX,hreg,ha,hr⟩

lemma ae_separation (X : Cohort) (hX : X.Regular) (a : ℝ) (ha : 1 < a) :
    ∀ᵐ s ∂X.law, ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ᶠ R : ℝ in atTop,
      let K := window a R
      let p := X.raw s R K
      let q := X.joint s R
      let N := (scales q).H + 1
      let J := algorithm q ((scales q).κ/R)
      (∀ i : Fin X.n, BrightnessRotationRaw.score p.rows p.input.start i =
        TwoSampleQuadraticPerceptron.margin .conv X.d (BrightnessScaledTwoTap.amplify R (X.x i))
          (BrightnessScaledTwoTap.start q)) ∧
      BrightnessScaledTwoTap.family q J ∧ (N : ℝ) ≤ C*Real.log R ∧ m*N ≤ K ∧
      (∀ (o : Oracle (Space X.d) (BrightnessScaledTwoTap.Reply X.d)),
        (∀ h w ξ, o.answer h w ξ = BrightnessScaledTwoTap.answer q X.x w.2) →
          ∀ ξ, Fitted q X.x (execute o J (fun _ => N) () ξ)) ∧
      (∀ A, BrightnessRotationRaw.family p.input A →
        ∀ (o : Oracle _ _), (∀ h w ξ, o.answer h w ξ = BrightnessRotationRaw.answer p.rows w.2) →
        ∀ b ≤ K, ∀ seed ξ,
          ¬ BrightnessRotationRaw.fits p.rows (execute o A (fun _ => b) seed ξ)) := by
  filter_upwards [ae_region X,ae_native_clearance X hX ha] with s hreg hclear
  obtain ⟨c,hc,hclear⟩ := hclear
  let q := fun r => X.joint s r
  let N := fun r => (scales (q r)).H + 1
  have hQ : (q 1).Q ≠ 0 := div_ne_zero hreg.2.2.1 (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨hO,hscale⟩ := BrightnessLogarithmicScale.growth (q 1) hX.mass hX.margin
    hX.brightness hX.spatial hQ
  change (fun r => ((scales (q r)).H : ℝ)) =O[atTop] Real.log at hO
  have hN : (fun r => (N r : ℝ)) =O[atTop] Real.log := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using hO.add (BrightnessLogarithmicScale.const_log 1)
  obtain ⟨C,hC,hbound⟩ := isBigO_iff'.mp hN
  have hcap : ∀ᶠ r in atTop, (N r : ℝ) ≤ C*Real.log r := by
    filter_upwards [hbound,Real.tendsto_log_atTop.eventually_ge_atTop 0] with r hb hl
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (N r) : 0 ≤ (N r : ℝ)),abs_of_nonneg hl] using hb
  refine ⟨C,hC,fun m => ?_⟩
  filter_upwards [hcap,log_budget a C hcap hC m,hscale,
    eventual_prefix X hX s hreg a ha hc hclear,eventually_ge_atTop (1:ℝ)] with R hcap hm hs hp hR
  let K := window a R
  let p := X.raw s R K
  have hr := zero_lt_one.trans_le hR
  have hv : BrightnessScaledTwoTap.spec.valid (q R) :=
    ⟨hX.mass,hX.margin,hX.brightness,hX.spatial,hQ,hR,hs⟩
  have tune := BrightnessFirstFitParameters.tuning (q R) hv
  have hit := BrightnessFirstFitConvergence.hit (q R) X.x hv hX.geometry
  refine ⟨matched X s R hr K,BrightnessFirstFitExecution.allowed _ _ (div_pos tune.κpos hr),
    hcap,hm,?_,?_⟩
  · intro o ho ξ
    obtain ⟨k,hk,hfit⟩ := hit
    exact BrightnessFirstFitExecution.fitted_execute (q R) X.x _ hr o ho ξ (N R)
      ⟨k,hk.trans (Nat.le_succ _),hfit⟩
  · intro A hA o ho b hb seed ξ
    rw [execute_eq_of_answer_eq o (BrightnessRotationRaw.answer p.rows) (fun h w => ho h (0,w))]
    have hT := (BrightnessRotationRawDynamics.scale_prices p hp.1
      (le_refl (p.threshold*Real.log p.R))).1
    apply BrightnessRotationRawExecution.execute_fails p hp.1 A hA b hb _ _ seed
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg _)).trans hp.2.1
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb)
        hT.le) (sq_nonneg _)).trans hp.2.2

end LongTails.Proofs.BrightnessRandomSeparation
