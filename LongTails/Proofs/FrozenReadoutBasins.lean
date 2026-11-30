import LongTails.Proofs.FrozenNativeBasins
import LongTails.Proofs.FrozenReadoutExactFit

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace LongTails.Proofs.FrozenReadoutBasins

open LongTails.Setups
open BrightnessFrozenReadout
open ManySampleConvolutionalPerceptron (Space axis)
open FrozenNativeBasins
open FrozenReadoutExactFit
open FrozenAxialFeasibility
open FrozenLogitDynamics (force mass)

noncomputable def orient (X : Cohort) (s : Space X.d) : Fin X.n → ℝ := by
  classical
  exact if ∃ i, 0 < X.dc i ∧ native X s i ≤ 0 then -X.dc else X.dc

noncomputable def updates (X : Cohort) (s : Space X.d) : ℕ := by
  classical
  exact if ∀ i, 0 < native X s i then 0 else
    turns (force (orient X s) (native X s)) (mass (-orient X s)) + 1

lemma orient_repair (X : Cohort) (s : Space X.d) (hs : Repairable X.dc (X.detailScore s))
    (hf : ¬ ∀ i, 0 < native X s i) :
    ∃ y < 0, ∀ i, 0 < native X s i + orient X s i*y := by
  classical
  obtain ⟨t,ht⟩ := hs
  let Δ := t-gain s*⟪axis X.d,s.2⟫
  have hit (i : Fin X.n) : 0 < native X s i + X.dc i * Δ := by
    dsimp only [native,Δ]
    linarith [ht i]
  push Not at hf
  obtain ⟨l,hl⟩ := hf
  unfold orient
  split_ifs with h
  · obtain ⟨i,hi,hm⟩ := h
    have hΔ : 0 < Δ := pos_of_mul_pos_right (by linarith [hit i] : 0 < X.dc i*Δ) hi.le
    exact ⟨-Δ,neg_lt_zero.mpr hΔ,by simpa using hit⟩
  · push Not at h
    have hdn : X.dc l ≤ 0 := le_of_not_gt (fun hp => hl.not_gt (h l hp))
    have H : 0 < X.dc l*Δ := by linarith [hit l]
    exact ⟨Δ,lt_of_not_ge (fun hh => H.not_ge (mul_nonpos_of_nonpos_of_nonneg hdn hh)),hit⟩

lemma mass_pos {n : ℕ+} {d : Fin n → ℝ} {i : Fin n} (hi : 0 < d i) : 0 < mass d := by
  apply mul_pos (by positivity : 0 < (n : ℝ)⁻¹)
  exact Finset.sum_pos' (fun j _ => le_max_right _ _)
    ⟨i,Finset.mem_univ _,hi.trans_le (le_max_left _ _)⟩

lemma force_native (X : Cohort) (s : Space X.d) :
    force X.dc (native X s) = BrightnessNativeInitialization.firstVote X s := by
  rfl

lemma nonresonance (X : Cohort) (hX : X.Regular) :
    ∀ᵐ s : Space X.d ∂volume, gain s ≠ 0 →
      ∀ j : ℕ, force (orient X s) (native X s) ≠ j * mass (-orient X s) := by
  let B := Set.range (fun j : ℕ => (j : ℝ)*mass (-X.dc)) ∪
    Set.range (fun j : ℕ => -((j : ℝ)*mass X.dc))
  have hB : volume B = 0 := ((countable_range _).union (countable_range _)).measure_zero _
  have hn := BrightnessNativeInitialization.native_pullback X hX
    (measure_eq_zero_iff_ae_notMem.mp hB)
  filter_upwards [hn] with s hs hg j
  have h := hs hg
  dsimp only [orient]
  split_ifs
  · rw [neg_neg,FrozenLogitDynamics.force_neg,force_native]
    intro he
    exact h (Or.inr ⟨j,by linarith⟩)
  · rw [force_native]
    intro he
    exact h (Or.inl ⟨j,he.symm⟩)

lemma easy (X : Cohort) (hX : X.Regular) (s : Space X.d) (hg : gain s ≠ 0)
    (hn : ∀ j : ℕ, force (orient X s) (native X s) ≠ j*mass (-orient X s))
    (hs : Repairable X.dc (X.detailScore s)) :
    ∀ᶠ R : ℝ in atTop, Exact X s R (updates X s) := by
  classical
  unfold updates
  split_ifs with hf
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    refine ⟨⟨1,zero_lt_one,(frozen_iff X s hg hR 1 0).mpr ⟨0,le_rfl,hf⟩⟩,by simp⟩
  · have hdir : orient X s = X.dc ∨ orient X s = -X.dc := by unfold orient; split_ifs <;> simp
    have hB : 0 < mass (-orient X s) := by
      rcases hdir with h | h
      · rw [h]
        exact mass_pos (i := X.j) (neg_pos.mpr hX.neg)
      · rw [h,neg_neg]
        exact mass_pos hX.pos
    have hrepair := orient_repair X s hs hf
    push Not at hf
    exact exact_oriented X s hg _ hdir hf hrepair hB hn

lemma tap_health (X : Cohort) :
    ∀ᵐ s : Space X.d ∂volume, gain s ≠ 0 ∧ s.1.1-s.1.2 ≠ 0 := by
  let A := LinearMap.fst ℝ ℝ ℝ
  let B := LinearMap.snd ℝ ℝ ℝ
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h₁ : (A+B) ((1,0) : ℝ × ℝ) ≠ 0 := by norm_num [A,B]
  have h₂ : (A-B) ((1,0) : ℝ × ℝ) ≠ 0 := by norm_num [A,B]
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (MeasurableSet.inter
    ((isOpen_ne_fun (by unfold gain; fun_prop) continuous_const).measurableSet)
    ((isOpen_ne_fun (by fun_prop) continuous_const).measurableSet))).mpr
  filter_upwards [linear_nonzero _ h₁,linear_nonzero _ h₂] with t h₁ h₂
  exact ae_of_all _ fun _ => ⟨h₁,h₂⟩

end LongTails.Proofs.FrozenReadoutBasins
