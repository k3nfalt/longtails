import LongTails.Proofs.FrozenReadoutBasins
import LongTails.Proofs.FrozenSeparableLogistic
import LongTails.Proofs.BrightnessFirstFitConvergence
import LongTails.Proofs.BrightnessFirstFitExecution
import LongTails.Proofs.BrightnessLogarithmicScale
import Mathlib.Data.ENat.Lattice

open OracleTemplate Filter Asymptotics
open scoped Topology

namespace LongTails.Proofs.FrozenFirstPass

open LongTails.Setups
open BrightnessFrozenReadout
open ManySampleConvolutionalPerceptron (Space)
open BrightnessScaledTwoTap (Fitted scales)
open FrozenReadoutExactFit (frozenOutput oracle Exact)
open LongTails.Algorithms.BrightnessScaledTwoTap (algorithm)

noncomputable def passes (P : ℕ → Prop) : ℕ∞ := by
  classical
  exact if h : ∃ k, P k then ((Nat.find h + 1 : ℕ) : ℕ∞) else ⊤

lemma detected {P : ℕ → Prop} (h : ∃ k, P k) :
    P ((passes P).toNat - 1) ∧ 0 < (passes P).toNat ∧ passes P ≠ ⊤ := by
  classical
  rw [passes,dite_eq_left h,ENat.toNat_natCast]
  exact ⟨by simpa using Nat.find_spec h,Nat.succ_pos _,ENat.natCast_ne_top _⟩

lemma min_le {P : ℕ → Prop} {k : ℕ} (hk : P k) : (passes P).toNat ≤ k+1 := by
  classical
  have h : ∃ l, P l := ⟨k,hk⟩
  rw [passes,dite_eq_left h,ENat.toNat_natCast]
  exact Nat.succ_le_succ (Nat.find_min' h hk)

lemma passes_mono {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) : passes Q ≤ passes P := by
  classical
  by_cases hp : ∃ k, P k
  · have hq := hp.imp h
    simpa [passes,hp,hq] using Nat.find_min' hq (h _ (Nat.find_spec hp))
  · simp [passes,hp]

lemma passes_union {ι : Type*} (P : ι → ℕ → Prop) :
    passes (fun k => ∃ i, P i k) = ⨅ i, passes (P i) := by
  classical
  apply le_antisymm
  · exact le_iInf fun i => passes_mono fun k h => ⟨i,h⟩
  · by_cases h : ∃ k, ∃ i, P i k
    · obtain ⟨i,hi⟩ := Nat.find_spec h
      have he : ∃ k, P i k := ⟨_,hi⟩
      apply (iInf_le _ i).trans
      simpa [passes,h,he] using Nat.find_min' he hi
    · simp [passes,h]

noncomputable def jointOutput (X : Cohort) (s : Space X.d) (R : ℝ) (k : ℕ) :=
  let q := X.joint s R
  execute (oracle X s R) (algorithm q ((scales q).κ/R)) (fun _ => k) ()

noncomputable def jointTime (X : Cohort) (s : Space X.d) (R : ℝ) :=
  passes (fun k => Fitted (X.joint s R) X.x (jointOutput X s R k))

noncomputable def frozenTime (X : Cohort) (s : Space X.d) (R η : ℝ) :=
  passes (fun k => Fitted (X.joint s R) X.x (frozenOutput X s R η k))

noncomputable def best (X : Cohort) (s : Space X.d) (R : ℝ) :=
  ⨅ η : {r : ℝ // 0 < r}, frozenTime X s R η

lemma best_passes (X : Cohort) (s : Space X.d) (R : ℝ) : best X s R =
    passes (fun k => ∃ η > 0, Fitted (X.joint s R) X.x (frozenOutput X s R η k)) := by
  unfold best frozenTime
  rw [← passes_union]
  congr 1
  funext k
  exact propext ⟨fun ⟨η,h⟩ => ⟨η,η.property,h⟩,fun ⟨η,hη,h⟩ => ⟨⟨η,hη⟩,h⟩⟩

lemma exact_time (X : Cohort) (s : Space X.d) {R : ℝ} {K : ℕ} (he : Exact X s R K) :
    best X s R = ((K+1 : ℕ) : ℕ∞) := by
  classical
  rw [best_passes,passes,dite_eq_left ⟨K,he.1⟩]
  congr 2
  apply Nat.le_antisymm (Nat.find_min' _ he.1)
  by_contra! hh
  obtain ⟨η,hη,hf⟩ := Nat.find_spec (show ∃ k, ∃ η > 0, Fitted (X.joint s R) X.x (frozenOutput X s R η k)
    from ⟨K,he.1⟩)
  exact he.2 _ hh η hη hf

lemma finite_best (X : Cohort) (hX : X.Regular) (s : Space X.d) {R : ℝ} (hR : 0 < R)
    (hg : gain s ≠ 0) (hm : s.1.1-s.1.2 ≠ 0) :
    best X s R ≠ ⊤ ∧ ∃ η > 0, Fitted (X.joint s R) X.x
      (frozenOutput X s R η ((best X s R).toNat-1)) := by
  obtain ⟨k,hk⟩ := FrozenSeparableLogistic.finite X hX s hR hg hm
  have h := detected (P := fun k => ∃ η > 0, Fitted (X.joint s R) X.x (frozenOutput X s R η k))
    ⟨k,1,zero_lt_one,hk⟩
  simpa only [best_passes] using And.intro h.2.2 h.1

lemma joint_bound (X : Cohort) (hX : X.Regular) (s : Space X.d) (hm : s.1.1-s.1.2 ≠ 0) :
    ∃ C > (0:ℝ), ∀ᶠ R : ℝ in atTop,
      jointTime X s R ≠ ⊤ ∧ 0 < (jointTime X s R).toNat ∧
      ((jointTime X s R).toNat : ℝ) ≤ C*Real.log R := by
  let q := fun R => X.joint s R
  have hQ : (q 1).Q ≠ 0 := div_ne_zero hm (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨hO,hscale⟩ := BrightnessLogarithmicScale.growth (q 1) hX.mass hX.margin
    hX.brightness hX.spatial hQ
  change (fun r => ((scales (q r)).H : ℝ)) =O[atTop] Real.log at hO
  let N := fun R => (scales (q R)).H + 1
  have hN : (fun r => (N r : ℝ)) =O[atTop] Real.log := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using hO.add (BrightnessLogarithmicScale.const_log 1)
  obtain ⟨C,hC,hcap⟩ := isBigO_iff'.mp hN
  refine ⟨C,hC,?_⟩
  filter_upwards [hcap,hscale,eventually_ge_atTop (1:ℝ)] with R hc hs hR
  have hr := zero_lt_one.trans_le hR
  have hv : BrightnessScaledTwoTap.spec.valid (q R) :=
    ⟨hX.mass,hX.margin,hX.brightness,hX.spatial,hQ,hR,hs⟩
  let H := (scales (q R)).H
  have hit := BrightnessFirstFitConvergence.hit (q R) X.x hv hX.geometry
  have hf : Fitted (q R) X.x (jointOutput X s R H) :=
    BrightnessFirstFitExecution.fitted_execute (q R) X.x _ hr (oracle X s R) (fun _ _ _ => rfl)
      (fun _ => ()) H hit
  have d := detected (P := fun k => Fitted (q R) X.x (jointOutput X s R k)) ⟨H,hf⟩
  refine ⟨d.2.2,d.2.1,?_⟩
  have hle : (jointTime X s R).toNat ≤ N R := min_le (P := fun k => Fitted _ _ (jointOutput X s R k)) hf
  exact (Nat.cast_le.mpr hle).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hR)] using hc)

end LongTails.Proofs.FrozenFirstPass
