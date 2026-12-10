import LongTails.Proofs.StrongGrowthSplitWarmRisk

open MeasureTheory Set

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

lemma warm_raw_step (p : Params) {f : Space p → ℝ} (u : Space p)
    (hg : ∀ x, HasGradientAt f (gradient f x) x) (hcont : Continuous (gradient f))
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (hR : 0 < p.R)
    (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R) (hmin : IsMinOn f univ u)
    (hgs : ∀ x y, ‖gradient f x-gradient f y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x-y‖)
    (k : ℕ) (hk : k < horizon p) (s : State p) (v : Space p)
    (hp : ‖v-gradient f s.2.2.1‖ ≤ ‖gradient f s.2.2.1‖/8)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → Space p) (hm : Measurable m) (hi : Integrable m P)
    (hi2 : Integrable (fun ξ => ‖m ξ‖^2) P) (hmean : (∫ ξ, m ξ ∂P) = gradient f s.2.2.1)
    (hraw : (∫ ξ, ‖m ξ‖^2 ∂P) ≤ 4*‖gradient f s.2.2.1‖^2) :
    (∫ ξ, score p f u (k+1,warm p s v (m ξ)) ∂P) ≤ warmRisk p f u k s := by
  let x := s.2.2.1
  by_cases hx : ‖x-p.x0‖ ≤ p.R
  · by_cases hflag : s.1 = true
    · by_cases hv : ‖v‖ ≤ threshold p
      · simp only [warm, hflag, hv, decide_true, Bool.not_true, Bool.false_or, ite_true,
          integral_const, probReal_univ, one_smul]
        apply (score_warm_bound p f u hR _ hk false x).trans
        have hh := warm_accepted p u hg hc h0 hR hQ hu x v hx hp hv
        simp only [warmRisk,warmState,hflag,Bool.false_eq_true,ite_true,ite_false]
        change (if ‖x-p.x0‖ ≤ p.R then _ else _) ≤ (if ‖x-p.x0‖ ≤ p.R then _ else _)
        simp only [hx,ite_true]
        apply hh.trans
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (retention_mem p hR).1 _) (by positivity))
      let J := scale p
      let h := p.R/J
      let w := fun ξ => project p (x-(h/‖v‖) • m ξ)
      let D := 4*p.R^2
      let t := retention p ^ (horizon p-(k+1))
      have ht : 0 ≤ t := pow_nonneg (retention_mem p hR).1 _
      have hD : 0 < D := by dsimp [D]; positivity
      have hiw := warm_mean_step p hg hcont hc h0 hR hgs u x v hmin hu hp (lt_of_not_ge hv)
        P m hm hi hi2 hmean hraw
      change Integrable (fun ξ => ‖w ξ-u‖^2) P ∧ (∫ ξ, ‖w ξ-u‖^2 ∂P) ≤ ‖x-u‖^2-h^2 at hiw
      have hw (ξ) : warm p s v (m ξ) = warmState p true (w ξ) := by
        simp [warm,hflag,hv,w,h,J,x,div_div]
      have hbound (ξ) : score p f u (k+1,warm p s v (m ξ)) ≤
          baseRisk p+t*(1+‖w ξ-u‖^2/D) := by
        rw [hw]
        apply (score_warm_bound p f u hR _ hk true _).trans_eq
        have hb := project_mem p hR.le (x-(h/‖v‖) • m ξ)
        change ‖w ξ-p.x0‖ ≤ p.R at hb
        exact ite_eq_left hb
      have hB : Integrable (fun ξ => 1+‖w ξ-u‖^2/D) P := (integrable_const (μ := P) (1:ℝ)).add (hiw.1.div_const D)
      have hB' : Integrable (fun ξ => baseRisk p+t*(1+‖w ξ-u‖^2/D)) P := (integrable_const (μ := P) (baseRisk p)).add (hB.const_mul t)
      have he := integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
        (score_mem p f u hR hQ hu (k+1,warm p s v (m ξ))).1) hB' (Filter.Eventually.of_forall hbound)
      rw [integral_add (integrable_const _) (hB.const_mul t), integral_const_mul,
        integral_add (integrable_const _) (hiw.1.div_const D), integral_div] at he
      simp only [integral_const, probReal_univ, one_smul] at he
      unfold warmRisk
      change _ ≤ (if ‖x-p.x0‖ ≤ p.R then _ else _)
      rw [ite_eq_left hx, hflag, ite_eq_left rfl]
      rw [show horizon p-k = horizon p-(k+1)+1 by omega,pow_succ]
      change _ ≤ baseRisk p+t*retention p*(1+‖x-u‖^2/D)
      apply he.trans
      rw [mul_assoc]
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ ht)
      have hx' : ‖x-u‖ ≤ 2*p.R := (norm_sub_le_norm_sub_add_norm_sub _ p.x0 _).trans (by linarith)
      have hh : ‖x-u‖^2 ≤ D := by dsimp [D]; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx' 2]
      have hJ := scale_ge_one p hR
      have hj : 0 < J := lt_of_lt_of_le zero_lt_one hJ
      apply (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hiw.2 hD.le)).trans
      change 1+(‖x-u‖^2-(p.R/J)^2)/D ≤ (1-1/(8*J^2))*(1+‖x-u‖^2/D)
      field_simp [hD.ne',hj.ne']
      dsimp [D] at *
      nlinarith only [hh]
    · have hf : s.1 = false := Bool.eq_false_iff.mpr hflag
      simp only [warm,hf,Bool.not_false,Bool.true_or,ite_true,integral_const,probReal_univ,one_smul]
      apply (score_warm_bound p f u hR _ hk false x).trans_eq
      simp [warmRisk,warmState,hf,x]
  · unfold warmRisk
    change _ ≤ (if ‖x-p.x0‖ ≤ p.R then _ else _)
    rw [ite_eq_right hx]
    simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
      (score_mem p f u hR hQ hu (k+1,warm p s v (m ξ))).1) (integrable_const (μ := P) (3:ℝ))
      (Filter.Eventually.of_forall fun ξ => (score_mem p f u hR hQ hu (k+1,warm p s v (m ξ))).2)

end OracleTemplate.StrongGrowthSplit
