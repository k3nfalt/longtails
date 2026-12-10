import LongTails.Proofs.StrongGrowthSplitWarmContraction
import LongTails.Proofs.StrongGrowthSplitExecution

open MeasureTheory Set

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

lemma integrate_pilot {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (B : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure B]
    (F : X × Y → ℝ) (hm : Measurable F) (hb : ∀ z, 0 ≤ F z ∧ F z ≤ 3)
    (bad : Set X) (hbad : MeasurableSet bad) {τ c : ℝ} (hτ : 0 ≤ τ)
    (hp : P bad ≤ ENNReal.ofReal τ) (hc : 0 ≤ c)
    (hgood : ∀ x ∉ bad, (∫ y, F (x,y) ∂B) ≤ c) :
    (∫ z, F z ∂P.prod B) ≤ c+3*τ := by
  classical
  have hi : Integrable F (P.prod B) := (integrable_const (3:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]; exact (hb z).2)
  rw [integral_prod _ hi]
  let V := fun x => c + bad.indicator (fun _ => (3:ℝ)) x
  have hV : Integrable V P := (integrable_const c).add ((integrable_const (3:ℝ)).indicator hbad)
  have hdom (x : X) : (∫ y, F (x,y) ∂B) ≤ V x := by
    by_cases hx : x ∈ bad
    · simp only [V,Set.indicator_of_mem hx]
      apply le_trans _ (le_add_of_nonneg_left hc)
      simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => (hb (x,y)).1)
        (integrable_const (μ := B) (3:ℝ)) (Filter.Eventually.of_forall fun y => (hb (x,y)).2)
    · simpa [V,hx] using hgood x hx
  apply (integral_mono hi.integral_prod_left hV hdom).trans
  unfold V
  rw [integral_add (integrable_const c) ((integrable_const (3:ℝ)).indicator hbad),
    integral_indicator_const _ hbad]
  simp only [integral_const,probReal_univ,smul_eq_mul]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal hτ] at ht
  change P.real bad ≤ τ at ht
  linarith

lemma block_drift (p : Params) {f : Space p → ℝ} (u : Space p)
    (hg : ∀ x, HasGradientAt f (gradient f x) x) (hcont : Continuous (gradient f))
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (hR : 0 < p.R)
    (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R) (hmin : IsMinOn f univ u)
    (hgs : ∀ x y, ‖gradient f x-gradient f y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x-y‖)
    (μ : Measure p.Ω) [IsProbabilityMeasure μ] {g : Space p → p.Ω → Space p}
    (ho : LongTails.Setups.GapSmoothStrongGrowth.IsStrongGrowthOracle μ f g p.ρ)
    (s : ℕ × State p) :
    let P := Measure.pi fun _ : Fin ((groups p+2)*batch p) => μ
    let F := fun ξ => score p f u (transition p g s (unpack p ξ))
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ score p f u s + 3*(1/2:ℝ)^(groups p+1) := by
  let B := Measure.pi fun _ : Fin (batch p) => μ
  let M := Measure.pi fun _ : Fin (groups p+1) => B
  let x := if s.1 < horizon p then s.2.2.2.1 else predictor p s.2
  let bad := {ξ | ‖gradient f x‖/8 < ‖pilotMean p g x ξ-gradient f x‖}
  let F := fun z : Draw p => score p f u (transition p g s z)
  have hf : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x => (hg x).differentiableAt.continuousAt)).measurable
  have hF : Measurable F := (measurable_score p hf u).comp
    ((measurable_transition p ho.measurable).comp (measurable_const.prodMk measurable_id))
  have hb (z : Draw p) := score_mem p f u hR hQ hu (transition p g s z)
  have hpres := unpack_law p μ
  constructor
  · exact (integrable_const (3:ℝ)).mono' (hF.comp hpres.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]; exact (hb _).2)
  change (∫ ξ, F (unpack p ξ) ∂_) ≤ _
  apply (hpres.hasLaw.integral_comp hF.aestronglyMeasurable).le.trans
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const
    (((measurable_pilotMean p ho.measurable (measurable_const (a := x)) measurable_id).sub_const _).norm)
  apply integrate_pilot M B F hF hb bad hbad (by positivity) (pilot_failure p μ ho x)
    (score_mem p f u hR hQ hu s).1
  intro ξ hξ
  have hp : ‖pilotMean p g x ξ-gradient f x‖ ≤ ‖gradient f x‖/8 := le_of_not_gt hξ
  obtain ⟨hm,hi,hmean,hvar,hsmall⟩ := batchMean_moments p μ ho x
  obtain ⟨hi2,hraw⟩ := GapStrongGrowth.raw_moment_of_centered hm (gradient f x) hvar
    (hsmall.trans (by nlinarith only [sq_nonneg ‖gradient f x‖]))
  by_cases hk : s.1 < horizon p
  · simpa only [F,transition,score, hk, ite_true,x] using
      warm_raw_step p u hg hcont hc h0 hR hQ hu hmin hgs s.1 hk s.2 (pilotMean p g x ξ)
        (by simpa [x,hk] using hp) B (batchMean p g x) hm hi hi2 (by simpa [x,hk] using hmean)
        (by simpa [x,hk] using hraw)
  · have hk' : ¬ s.1+1 < horizon p := by omega
    have he : s.1+1-horizon p = (s.1-horizon p)+1 := by omega
    simpa only [F,transition,score,hk,hk',ite_false,he,x] using
      risk_raw_step p u hg hcont hc h0 hR hQ hu hgs (s.1-horizon p) s.2 (pilotMean p g x ξ)
        (by simpa [x,hk] using hp) B (batchMean p g x) hm hi hi2 (by simpa [x,hk] using hmean)
        (by simpa [x,hk] using hraw)

end OracleTemplate.StrongGrowthSplit
