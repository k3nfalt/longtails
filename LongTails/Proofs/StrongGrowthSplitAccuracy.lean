import LongTails.Proofs.StrongGrowthSplitBlockDrift

open MeasureTheory Set

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open ContinuizedSimilarQuasar

lemma score_initial (p : Params) (f : Space p → ℝ) (u : Space p)
    (hR : 0 < p.R) (h1 : 0 ≤ p.L1) (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R) :
    score p f u (0,warmState p true p.x0) ≤ baseRisk p+3/2*(retention p)^(horizon p) := by
  have hK : 0 < horizon p := by
    apply Nat.ceil_pos.mpr
    have hq : 0 < confidence p := by linarith
    have := mul_nonneg h1 hR.le
    positivity
  have hr : ‖p.x0-u‖^2/(4*p.R^2) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg p.R])
  simp only [score,hK,ite_true,warmRisk,warmState,sub_self,norm_zero,hR.le,Nat.sub_zero]
  have hh := mul_le_mul_of_nonneg_left hr (pow_nonneg (retention_mem p hR).1 (horizon p))
  linarith

lemma finite_accuracy (p : Params) {f : Space p → ℝ} (u : Space p)
    (hg : ∀ x, HasGradientAt f (gradient f x) x) (hcont : Continuous (gradient f))
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (h1 : 0 ≤ p.L1) (hR : 0 < p.R)
    (hε : 0 < p.ε) (hd : 0 < p.δ) (hd1 : p.δ < 1) (hu : ‖p.x0-u‖ ≤ p.R)
    (hmin : IsMinOn f univ u)
    (hgs : ∀ x y, ‖gradient f x-gradient f y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x-y‖)
    (μ : Measure p.Ω) [IsProbabilityMeasure μ] {g : Space p → p.Ω → Space p}
    (ho : LongTails.Setups.GapSmoothStrongGrowth.IsStrongGrowthOracle μ f g p.ρ) :
    let k := 2*horizon p
    let init := (0,warmState p true p.x0)
    let run := fun ξ : Fin k → Block p => iterateSamples (transition p g) k init
      (fun i => unpack p (ξ i))
    let B := Measure.pi fun _ : Fin ((groups p+2)*batch p) => μ
    Measurable (fun ξ => (run ξ).2.2.2.1) ∧
      (Measure.pi fun _ : Fin k => B) {ξ | p.ε < f (run ξ).2.2.2.1-f u} ≤ ENNReal.ofReal p.δ := by
  let K := horizon p
  let k := 2*K
  let init : ℕ × State p := (0,warmState p true p.x0)
  let B : ProbabilityMeasure (Block p) := ⟨Measure.pi fun _ => μ,inferInstance⟩
  let advance := fun s ξ => transition p g s (unpack p ξ)
  let run := fun ξ : Fin k → Block p => iterateSamples advance k init ξ
  have heq (n : ℕ) (s : ℕ × State p) (ξ : Fin n → Block p) :
      iterateSamples advance n s ξ = iterateSamples (transition p g) n s (fun i => unpack p (ξ i)) := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact ih _ _
  have htime (n : ℕ) (s : ℕ × State p) (ξ : Fin n → Block p) :
      (iterateSamples advance n s ξ).1 = s.1+n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp only [iterateSamples,ih]; change (s.1+1)+n = _; omega
  have hA := (measurable_transition p ho.measurable).comp
    (measurable_fst.prodMk ((unpack_law p μ).measurable.comp measurable_snd))
  have hm : Measurable run := (GapStrongGrowth.iterateSamples_measurable hA k).comp
    (measurable_const.prodMk measurable_id)
  have hf : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x => (hg x).differentiableAt.continuousAt)).measurable
  have hQ : 1 ≤ confidence p := by linarith [confidence_ge p hd hd1]
  let V := score p f u
  let τ := (1/2:ℝ)^(groups p+1)
  have hstep (s : ℕ × State p) := block_drift p u hg hcont hc h0 hR hQ hu hmin hgs μ ho s
  have he := GapStrongGrowth.iterateSamples_measurable_integral hA B V
    (measurable_score p hf u) (fun s => (score_mem p f u hR hQ hu s).1)
    (q := 1) (r := 3*τ) (by norm_num) (fun s => by simpa only [one_mul,V,B,τ,ProbabilityMeasure.coe_mk] using hstep s) k init
  let P : Measure (Fin k → Block p) := Measure.pi fun _ : Fin k => (B : Measure (Block p))
  let bad := {ξ | p.ε < f (run ξ).2.2.2.1-f u}
  have hb : MeasurableSet bad := measurableSet_lt measurable_const ((hf.comp hm.snd.snd.snd.fst).sub_const _)
  have hdom (ξ) : bad.indicator (fun _ => (1:ℝ)) ξ ≤ V (run ξ) := by
    by_cases hh : ξ ∈ bad
    · rw [Set.indicator_of_mem hh]
      have ht : (run ξ).1 = 2*K := by simpa only [init,Nat.zero_add] using htime k init ξ
      have hcold : ¬ (run ξ).1 < horizon p := by change ¬ _ < K; omega
      change _ ≤ score p f u (run ξ)
      rw [score,ite_eq_right hcold,show (run ξ).1-horizon p = horizon p by change _-K=K; omega]
      exact (risk_terminal p hR h0 h1 hε hQ f u hmin (run ξ).2 hh).ge
    · rw [Set.indicator_of_notMem hh]; exact (score_mem p f u hR hQ hu _).1
  have hbad : P.real bad ≤ p.δ := by
    rw [← integral_indicator_one hb]
    apply (integral_mono ((integrable_const (1:ℝ)).indicator hb) he.1 hdom).trans
    apply he.2.trans
    have hs := score_initial p f u hR h1 hQ hu
    have hcost := confidence_budget p hR h1 hd hd1
    simp only [one_pow,one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    dsimp only [V,init,τ,k,K]
    push_cast
    linarith
  dsimp only
  simp_rw [← heq]
  exact ⟨hm.snd.snd.snd.fst,(ofReal_measureReal (measure_ne_top P bad)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hbad)⟩

end OracleTemplate.StrongGrowthSplit
