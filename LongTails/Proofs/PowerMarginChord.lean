import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace LongTails.Proofs.PowerMarginChord

variable {a : ℝ} {f : ℝ → ℝ}

lemma translates_contract (hf : ConvexOn ℝ (Icc a 1) f) (hm : StrictMonoOn f (Icc a 1))
    {x y s t δ : ℝ} (hx : x ∈ Icc a 1) (hy : y ∈ Icc a 1)
    (hs : s ∈ Icc a 1) (ht : t ∈ Icc a 1)
    (hxs : f s = f x + δ) (hyt : f t = f y + δ) (hd : 0 ≤ δ) (hxy : x ≤ y) :
    t - s ≤ y - x := by
  by_contra! h
  have hst : s < t := by linarith
  have hle : x ≤ s := (hm.le_iff_le hx hs).mp (by linarith)
  have h₁ : f x < f t := lt_of_le_of_lt (by linarith : f x ≤ f s) (hm hs ht hst)
  have hxt : x < t := hle.trans_lt hst
  have hy' : y < t := by linarith
  have hsec (z : ℝ) (hz : z ∈ Icc a 1) (hxz : x ≤ z) (hzt : z ≤ t) :
      (t - x) * (f z - f x) ≤ (z - x) * (f t - f x) := by
    rcases hxz.eq_or_lt with rfl | hl
    · simp
    have h₂ := hf.secant_mono hx hz ht hl.ne' hxt.ne' hzt
    nlinarith only [(div_le_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hxt)).mp h₂]
  have he : 0 < ((t - s) - (y - x)) * (f t - f x) :=
    mul_pos (sub_pos.mpr h) (sub_pos.mpr h₁)
  nlinarith only [hsec s hs hle hst.le, hsec y hy hxy hy'.le, he, congrArg (fun b => (t - x) * b)
    (show f s - f x = f t - f y by linarith)]

lemma translated_volume (hf : ConvexOn ℝ (Icc a 1) f) (hm : StrictMonoOn f (Icc a 1))
    (hcont : ContinuousOn f (Icc a 1)) {δ : ℝ} (hd : 0 ≤ δ) (B : Set ℝ) :
    volume {s ∈ Icc a 1 | f a ≤ f s - δ ∧ f s - δ ∈ B} ≤
      volume {s ∈ Icc a 1 | f s ∈ B} := by
  classical
  let S := {s ∈ Icc a 1 | f a ≤ f s - δ ∧ f s - δ ∈ B}
  let U := {s ∈ Icc a 1 | f s ∈ B}
  let V := {x ∈ U | ∃ s ∈ S, f s = f x + δ}
  have hv (x : ℝ) : ∃ s, x ∈ V → s ∈ S ∧ f s = f x + δ := by
    by_cases hx : x ∈ V
    · obtain ⟨s, hs⟩ := hx.2
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => False.elim (hx h)⟩
  choose T hT using hv
  have hu : S ⊆ T '' V := by
    intro s hs
    have ht : ContinuousOn f (Icc a s) := hcont.mono (Icc_subset_Icc_right hs.1.2)
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hs.1.1 ht
      (show f s - δ ∈ Icc (f a) (f s) from ⟨hs.2.1, by linarith⟩)
    have hx' : x ∈ V := ⟨⟨⟨hx.1, hx.2.trans hs.1.2⟩, he.symm ▸ hs.2.2⟩, s, hs, by linarith⟩
    exact ⟨x, hx', hm.injOn (hT x hx').1.1 hs.1 (by linarith [(hT x hx').2])⟩
  have hg (x y : ℝ) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) : dist (T x) (T y) ≤ dist x y := by
    have h₁ := translates_contract hf hm hx.1.1 hy.1.1 (hT x hx).1.1 (hT y hy).1.1
      (hT x hx).2 (hT y hy).2 hd hxy
    have h₂ := (hm.le_iff_le (hT x hx).1.1 (hT y hy).1.1).mp
      (by rw [(hT x hx).2, (hT y hy).2]; exact add_le_add_left (hm.monotoneOn hx.1.1 hy.1.1 hxy) _)
    rwa [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
  have hL : LipschitzOnWith 1 T V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [NNReal.coe_one, one_mul]
    rcases le_total x y with h | h
    · exact hg x y hx hy h
    · rw [dist_comm, dist_comm x]
      exact hg y x hy hx h
  have hvol : volume (T '' V) ≤ volume V := by
    simpa using hL.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
  exact (measure_mono hu).trans (hvol.trans (measure_mono fun _ hx => hx.1))

lemma surplus (hf : ConvexOn ℝ (Icc a 1) f) (hm : StrictMonoOn f (Icc a 1))
    (hcont : ContinuousOn f (Icc a 1)) (hfm : Measurable f)
    {δ : ℝ} (hd : 0 ≤ δ) {L : ℝ} (hL : 0 < L)
    (hsec : ∀ s ∈ Icc a 1, L * (s - a) ≤ f s - f a)
    {R : ℝ → ℝ} (hR : Measurable R)
    (hi : IntegrableOn (fun s => R (f s)) (Icc a 1))
    (hj : IntegrableOn (fun s => R (f s - δ)) (Icc a 1))
    (hn : ∀ s ∈ Icc a 1, 0 ≤ R (f s)) {B : ℝ}
    (hb : ∀ s ∈ Icc a 1, f s - δ < f a → R (f s - δ) ≤ B) (hb₀ : 0 ≤ B) :
    (∫ s in Icc a 1, R (f s - δ)) ≤ (∫ s in Icc a 1, R (f s)) + δ / L * B := by
  let μ := volume.restrict (Icc a 1)
  let g (s : ℝ) := f s - δ
  let S := {s | f a ≤ g s}
  let U := Icc a (a + δ / L)
  have hg : Measurable g := hfm.sub measurable_const
  have hS : MeasurableSet S := measurableSet_le measurable_const hg
  have hU : MeasurableSet U := measurableSet_Icc
  have hdom : (μ.restrict S).map g ≤ μ.map f := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.map_apply hg hA, Measure.map_apply hfm hA]
    unfold μ
    rw [Measure.restrict_restrict hS, Measure.restrict_apply (hg hA),
      Measure.restrict_apply (hfm hA)]
    convert translated_volume hf hm hcont hd A using 2
    · ext x
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, S, g]
      tauto
    · ext x
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      tauto
  have hi' : Integrable R (μ.map f) :=
    (integrable_map_measure hR.aestronglyMeasurable hfm.aemeasurable).mpr hi
  have hn' : 0 ≤ᵐ[μ.map f] R := by
    apply (ae_map_iff hfm.aemeasurable (measurableSet_le measurable_const hR)).mpr
    exact ae_restrict_of_forall_mem measurableSet_Icc hn
  have h₁ := integral_mono_measure hdom hn' hi'
  rw [integral_map hg.aemeasurable hR.aestronglyMeasurable,
    integral_map hfm.aemeasurable hR.aestronglyMeasurable, ← integral_indicator hS] at h₁
  have hu : μ.real U ≤ δ / L := by
    have h₀ : μ.real U ≤ volume.real U := ENNReal.toReal_mono (by simp [U, Real.volume_Icc])
      (Measure.restrict_le_self U)
    rw [Real.volume_real_Icc, add_sub_cancel_left, max_eq_left (div_nonneg hd hL.le)] at h₀
    exact h₀
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have h₂ : Integrable (U.indicator (fun _ => B)) μ := (integrable_const B).indicator hU
  have h₃ : Integrable (S.indicator (fun s => R (g s))) μ := Integrable.indicator hj hS
  refine (integral_mono_ae hj (h₃.add h₂) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a 1) measurableSet_Icc] with s hs
    change R (g s) ≤ S.indicator (fun i => R (g i)) s + U.indicator (fun _ => B) s
    by_cases h : s ∈ S
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hb₀) _)
    · have hlt : f s - δ < f a := lt_of_not_ge h
      have hsu : s ∈ U := ⟨hs.1, by
        rw [← sub_le_iff_le_add', le_div_iff₀ hL]
        nlinarith only [hsec s hs, hlt]⟩
      rw [indicator_of_notMem h, indicator_of_mem hsu, zero_add]
      exact hb s hs hlt
  · simp only [Pi.add_apply]
    rw [integral_add h₃ h₂, integral_indicator_const B hU, smul_eq_mul]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_right hu hb₀)

lemma power_gap {x y β : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hβ : 1 ≤ β) :
    (x - y) * y ^ (β - 1) ≤ x ^ β - y ^ β := by
  have hx := hy.trans_le hxy
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hxy (sub_nonneg.mpr hβ)) hx.le
  have he {a : ℝ} (ha : 0 < a) : a * a ^ (β - 1) = a ^ β := by
    rw [Real.rpow_sub ha, Real.rpow_one]
    field_simp
  rw [he hx] at h
  rw [sub_mul, he hy]
  gcongr

lemma power_integral {β δ z R : ℝ} (hβ : 1 ≤ β) (hd : 0 ≤ δ) (hR : 0 < R)
    (ha : a ≤ 3 / 4) (hc : ContinuousOn f (Icc a 1))
    (hpos : ∀ s ∈ Icc a 1, 0 < f s - δ - z)
    (hfar : ∀ s ∈ Icc (3 / 4 : ℝ) 1, R ≤ f s - δ - z) :
    δ * R ^ (β - 1) / 4 ≤
      (∫ s in Icc a 1, (f s - z) ^ β) - ∫ s in Icc a 1, (f s - δ - z) ^ β := by
  have hnn : 0 ≤ β := by linarith
  have h₁ : IntegrableOn (fun s => (f s - z) ^ β) (Icc a 1) :=
    ((hc.sub continuousOn_const).rpow_const (fun _ _ => Or.inr hnn)).integrableOn_Icc
  have h₂ : IntegrableOn (fun s => (f s - δ - z) ^ β) (Icc a 1) :=
    (((hc.sub continuousOn_const).sub continuousOn_const).rpow_const
      (fun _ _ => Or.inr hnn)).integrableOn_Icc
  let J := Icc (3 / 4 : ℝ) 1
  let b := δ * R ^ (β - 1)
  have hj : MeasurableSet J := measurableSet_Icc
  have he : ∫ s in Icc a 1, J.indicator (fun _ => b) s = b / 4 := by
    rw [integral_indicator_const b hj, Measure.real, Measure.restrict_apply hj,
      inter_eq_self_of_subset_left (show J ⊆ Icc a 1 from Icc_subset_Icc_left ha)]
    simp only [J, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 - 3 / 4),
      smul_eq_mul]
    ring
  rw [← integral_sub h₁ h₂, ← he]
  refine setIntegral_mono_on ((integrableOn_const (measure_Icc_lt_top.ne)).indicator hj)
    (h₁.sub h₂) measurableSet_Icc ?_
  intro s hs
  have h := power_gap (hpos s hs) (by linarith : f s - δ - z ≤ f s - z) hβ
  rw [show f s - z - (f s - δ - z) = δ by ring] at h
  by_cases ht : s ∈ J
  · rw [indicator_of_mem ht]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le (hfar s ht)
      (sub_nonneg.mpr hβ)) hd).trans h
  · rw [indicator_of_notMem ht]
    exact (mul_nonneg hd (Real.rpow_nonneg (hpos s hs).le _)).trans h

lemma averaged_margin (hf : ConvexOn ℝ (Icc a 1) f) (hm : StrictMonoOn f (Icc a 1))
    (hc : ContinuousOn f (Icc a 1)) (hfm : Measurable f)
    {β κ K δ z R L : ℝ} (hβ : 1 ≤ β) (hκ : 0 < κ) (hK : 0 < K) (hd : 0 ≤ δ)
    (ha : a ≤ 3 / 4) (hL : 0 < L) (hR : 0 < R)
    (hsec : ∀ s ∈ Icc a 1, L * (s - a) ≤ f s - f a)
    (hpos : ∀ s ∈ Icc a 1, 0 < f s - δ - z)
    (hfar : ∀ s ∈ Icc (3 / 4 : ℝ) 1, R ≤ f s - δ - z)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hi : IntegrableOn (fun s => ψ (f s - z)) (Icc a 1))
    (hj : IntegrableOn (fun s => ψ (f s - δ - z)) (Icc a 1))
    (hlo : ∀ s ∈ Icc a 1, κ * (f s - z) ^ β ≤ ψ (f s - z))
    (hup : ∀ s ∈ Icc a 1, ψ (f s - δ - z) ≤ K * (f s - δ - z) ^ β)
    (hcut : K * (f a - z) ^ β ≤ L * (κ * R ^ (β - 1) / 8)) :
    δ * (κ * R ^ (β - 1) / 8) ≤
      (∫ s in Icc a 1, ψ (f s - z)) - ∫ s in Icc a 1, ψ (f s - δ - z) := by
  let r (u : ℝ) := ψ (u - z) - κ * (u - z) ^ β
  have hr : Measurable r := by unfold r; fun_prop
  have hnn : 0 ≤ β := by linarith
  have h₁ : IntegrableOn (fun s => (f s - z) ^ β) (Icc a 1) :=
    ((hc.sub continuousOn_const).rpow_const (fun _ _ => Or.inr hnn)).integrableOn_Icc
  have h₂ : IntegrableOn (fun s => (f s - δ - z) ^ β) (Icc a 1) :=
    (((hc.sub continuousOn_const).sub continuousOn_const).rpow_const
      (fun _ _ => Or.inr hnn)).integrableOn_Icc
  have hl : ∀ s ∈ Icc a 1, 0 ≤ r (f s) := fun s hs => sub_nonneg.mpr (hlo s hs)
  have hu (s : ℝ) (hs : s ∈ Icc a 1) (ht : f s - δ < f a) :
      r (f s - δ) ≤ L * (κ * R ^ (β - 1) / 8) := by
    refine (sub_le_self _ (mul_nonneg hκ.le (Real.rpow_nonneg (hpos s hs).le _))).trans
      ((hup s hs).trans (le_trans ?_ hcut))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos s hs).le
      (sub_le_sub ht.le le_rfl) hnn) hK.le
  have hs := surplus hf hm hc hfm hd hL hsec hr
    (hi.sub (h₁.const_mul κ)) (hj.sub (h₂.const_mul κ)) hl hu (by positivity)
  unfold r at hs
  rw [integral_sub hj (h₂.const_mul κ), integral_sub hi (h₁.const_mul κ),
    integral_const_mul, integral_const_mul, ← mul_assoc, div_mul_cancel₀ _ hL.ne'] at hs
  have hpow := mul_le_mul_of_nonneg_left (power_integral hβ hd hR ha hc hpos hfar) hκ.le
  linarith only [hs, hpow]

end LongTails.Proofs.PowerMarginChord
