import LongTails.Proofs.FrozenFirstPass

open Filter Asymptotics MeasureTheory OracleTemplate
open scoped Topology RealInnerProductSpace

namespace LongTails.Proofs.FrozenReadoutClassification

open LongTails.Setups
open BrightnessFrozenReadout
open ManySampleConvolutionalPerceptron (Space)
open FrozenFirstPass (jointTime best joint_bound finite_best exact_time)
open FrozenAxialFeasibility (Repairable Deficit deficit_excludes)
open FrozenRotationHorizon (log_power_small large_valid)
open FrozenReadoutExactFit (frozenOutput oracle)
open FrozenReadoutBasins (updates)
open BrightnessRotationClearance (radius)
open BrightnessNativeInitialization (ae_native_clearance_volume)

def advantage (X : Cohort) (s : Space X.d) : Prop :=
  (fun R => ((jointTime X s R).toNat : ℝ)) =o[atTop] (fun R => ((best X s R).toNat : ℝ))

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

lemma hard_time (X : Cohort) (hX : X.Regular) (s : Space X.d)
    (hg : gain s ≠ 0) (hm : s.1.1-s.1.2 ≠ 0) (a : ℝ) (ha : 1 < a)
    (hn : ∃ c > (0:ℝ), ∀ R T k, c*radius a k ≤ ‖(X.raw s R T).phase k‖)
    (hard : Deficit X.dc (X.detailScore s)) :
    (∀ᶠ R : ℝ in atTop, window a R < (best X s R).toNat) ∧ advantage X s := by
  obtain ⟨c,hc,hclear⟩ := hn
  obtain ⟨i,j,u,hu,hu',hd,hs⟩ := hard
  let b := -(u*X.detailScore s i+(1-u)*X.detailScore s j)
  have hv := large_valid X hX s hg a ha hc hclear i j u hu hu' hd b (neg_pos.mpr hs)
    (by simp [b])
  have hlower : ∀ᶠ R : ℝ in atTop, window a R < (best X s R).toNat := by
    filter_upwards [hv,eventually_gt_atTop (0:ℝ)] with R hp hR
    obtain ⟨_,η,hη,hfit⟩ := finite_best X hX s hR hg hm
    by_contra! hle
    let A := LongTails.Algorithms.BrightnessFrozenReadout.algorithm (X.joint s R) η
    have hA : frozen (X.joint s R) A :=
      ⟨η,hη,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
    exact FrozenLogitExecution.fails ⟨X,s,R,a,b⟩ hp A hA (oracle X s R) (fun _ _ _ => rfl)
      _ ((Nat.sub_le _ _).trans hle) () (fun _ => ()) hfit
  refine ⟨hlower,?_⟩
  obtain ⟨C,hC,hJ⟩ := joint_bound X hX s hm
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨m,hm'⟩ := exists_nat_gt ε⁻¹
  have hscale := log_budget a C (N := fun R => (jointTime X s R).toNat)
    (hJ.mono (fun _ h => h.2.2)) hC m
  filter_upwards [hscale,hlower] with R hscale hlarge
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  have hh : ((m * (jointTime X s R).toNat : ℕ) : ℝ) ≤ (best X s R).toNat :=
    Nat.cast_le.mpr (hscale.trans hlarge.le)
  rw [Nat.cast_mul] at hh
  have hmul : 1 ≤ ε * (m:ℝ) := by
    have := mul_le_mul_of_nonneg_left hm'.le hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at this
  calc
    _ ≤ (ε*(m:ℝ))*(↑(jointTime X s R).toNat : ℝ) := le_mul_of_one_le_left (by positivity) hmul
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hε.le

lemma easy_no_advantage (X : Cohort) (hX : X.Regular) (s : Space X.d) (hm : s.1.1-s.1.2 ≠ 0)
    (K : ℕ) (h : ∀ᶠ R : ℝ in atTop, best X s R = ((K+1 : ℕ) : ℕ∞)) : ¬ advantage X s := by
  obtain ⟨_,_,hJ⟩ := joint_bound X hX s hm
  intro ho
  have ht := ho.bound (show 0 < (1:ℝ)/(2*(K+1)) by positivity)
  obtain ⟨R,hR,hj,hb⟩ := (h.and (hJ.and ht)).exists
  change ‖((jointTime X s R).toNat : ℝ)‖ ≤ 1/(2*((K:ℝ)+1)) * ‖((best X s R).toNat : ℝ)‖ at hb
  rw [hR,ENat.toNat_natCast] at hb
  simp only [Real.norm_eq_abs,Nat.abs_cast,Nat.cast_add,Nat.cast_one] at hb
  have he : (1:ℝ)/(2*((K:ℝ)+1))*((K:ℝ)+1) = 1/2 := by field_simp
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ K+1),he] at hb
  have hpos : (1:ℝ) ≤ (jointTime X s R).toNat := by exact_mod_cast hj.2.1
  linarith

lemma ae_classification (X : Cohort) (hX : X.Regular) (μ : Measure (Space X.d))
    (hμ : μ ≪ volume) (a : ℝ) (ha : 1 < a) :
    ∀ᵐ s ∂μ,
      (∀ R > 0, best X s R ≠ ⊤) ∧
      (∀ᶠ R : ℝ in atTop, jointTime X s R ≠ ⊤) ∧
      (advantage X s ↔ ¬ Repairable X.dc (X.detailScore s)) ∧
      (Repairable X.dc (X.detailScore s) →
        ∀ᶠ R : ℝ in atTop, best X s R = ((updates X s + 1 : ℕ) : ℕ∞)) ∧
      (¬ Repairable X.dc (X.detailScore s) →
        ∀ᶠ R : ℝ in atTop, window a R < (best X s R).toNat) := by
  apply hμ.ae_le
  filter_upwards [FrozenReadoutBasins.tap_health X,FrozenNativeBasins.ae_dichotomy X hX,
    FrozenReadoutBasins.nonresonance X hX,ae_native_clearance_volume X hX ha] with s ht hd hn hc
  obtain ⟨hg,hm⟩ := ht
  obtain ⟨_,_,hJ⟩ := joint_bound X hX s hm
  refine ⟨fun R hR => (finite_best X hX s hR hg hm).1,hJ.mono (fun _ h => h.1),?_⟩
  rcases hd with he | hh
  · have heasy := (FrozenReadoutBasins.easy X hX s hg (hn hg) he).mono fun _ => exact_time X s
    have hno := easy_no_advantage X hX s hm _ heasy
    exact ⟨⟨fun h => (hno h).elim,fun h => (h he).elim⟩,fun _ => heasy,fun h => (h he).elim⟩
  · obtain ⟨hb,ho⟩ := hard_time X hX s hg hm a ha (hc hg) hh
    have hno := deficit_excludes hh
    exact ⟨⟨fun _ => hno,fun _ => ho⟩,fun h => (hno h).elim,fun _ => hb⟩

lemma ae_separation (X : Cohort) (hX : X.Regular) :
    ∀ᵐ s ∂X.law, advantage X s := by
  have hl : X.law ≪ volume :=
    Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [ae_classification X hX X.law hl 2 (by norm_num),
    BrightnessNativeInitialization.ae_region X] with s h hs
  apply h.2.2.1.mpr
  apply deficit_excludes
  exact ⟨X.i,X.j,X.weight,hX.weight.1,hX.weight.2,hX.balance,neg_pos.mp hs.2.2.2⟩

end LongTails.Proofs.FrozenReadoutClassification
