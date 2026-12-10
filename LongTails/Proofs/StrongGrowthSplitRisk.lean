import LongTails.Proofs.StrongGrowthSplitCertificate
import LongTails.Proofs.StrongGrowthSplitMeasurable

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open LongTails.Proofs

noncomputable def tilt (p : Params) : ℝ := confidence p/(64*p.R^2)

noncomputable def risk (p : Params) (f : Space p → ℝ) (u : Space p)
    (k : ℕ) (s : State p) : ℝ :=
  if 0 < s.2.1 ∧ ‖s.2.2.2-p.x0‖ ≤ p.R then
    min 1 (Real.exp (tilt p*(energy p f u s + debt p k s.2.1-16*p.R^2)))
  else 1

lemma risk_mem (p : Params) (f : Space p → ℝ) (u : Space p) (k : ℕ) (s : State p) :
    0 ≤ risk p f u k s ∧ risk p f u k s ≤ 1 := by
  unfold risk
  split_ifs <;> simp [Real.exp_nonneg]

lemma measurable_risk {X : Type*} [MeasurableSpace X] (p : Params) {f : Space p → ℝ}
    (hf : Measurable f) (u : Space p) {k : X → ℕ} {s : X → State p} (hk : Measurable k)
    (hs : Measurable s) : Measurable (fun x => risk p f u (k x) (s x)) := by
  have hdebt : Measurable (fun x => debt p (k x) (s x).2.1) := by
    unfold debt progress
    apply Measurable.ite (measurableSet_le measurable_const hs.snd.fst) measurable_const
    fun_prop
  unfold risk energy
  apply Measurable.ite ((measurableSet_lt measurable_const hs.snd.fst).inter
    (measurableSet_le ((hs.snd.snd.snd).sub_const p.x0).norm measurable_const)) _ measurable_const
  fun_prop (disch := assumption)

lemma risk_terminal (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0) (h1 : 0 ≤ p.L1)
    (hε : 0 < p.ε) (hQ : 1 ≤ confidence p) (f : Space p → ℝ) (u : Space p)
    (hu : IsMinOn f univ u) (s : State p) (hbad : p.ε < f s.2.2.1-f u) :
    risk p f u (horizon p) s = 1 := by
  unfold risk
  split_ifs with he
  · apply min_eq_left
    apply Real.one_le_exp_iff.mpr
    have hq : 0 ≤ confidence p := by linarith
    exact mul_nonneg (div_nonneg hq (by positivity)) (sub_nonneg.mpr
      (terminal_certificate p hR h0 h1 hε hQ f u hu s he.1 hbad))
  · rfl

lemma risk_raw_step (p : Params) {f : Space p → ℝ} (u : Space p)
    (hg : ∀ x, HasGradientAt f (gradient f x) x) (hcont : Continuous (gradient f))
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (hR : 0 < p.R)
    (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R)
    (hgs : ∀ x y, ‖gradient f x-gradient f y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x-y‖)
    (k : ℕ) (s : State p) (v : Space p)
    (hp : ‖v-gradient f (predictor p s)‖ ≤ ‖gradient f (predictor p s)‖/8)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → Space p) (hm : Measurable m) (hi : Integrable m P)
    (hi2 : Integrable (fun ξ => ‖m ξ‖^2) P) (hmean : (∫ ξ, m ξ ∂P) = gradient f (predictor p s))
    (hraw : (∫ ξ, ‖m ξ‖^2 ∂P) ≤ 4*‖gradient f (predictor p s)‖^2) :
    (∫ ξ, risk p f u (k+1) (cold p s v (m ξ)) ∂P) ≤ risk p f u k s := by
  have hf : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x => (hg x).differentiableAt.continuousAt)).measurable
  let z := fun ξ => cold p s v (m ξ)
  have hz : Measurable z := measurable_cold p measurable_const measurable_const hm
  have hi' : Integrable (fun ξ => risk p f u (k+1) (z ξ)) P :=
    (integrable_const (μ := P) (1:ℝ)).mono'
      (measurable_risk p hf u measurable_const hz).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (risk_mem ..).1]; exact (risk_mem ..).2)
  have hone : (∫ ξ, risk p f u (k+1) (z ξ) ∂P) ≤ 1 := by
    simpa using integral_mono hi' (integrable_const (1:ℝ)) (fun ξ => (risk_mem p f u (k+1) (z ξ)).2)
  unfold risk
  split_ifs with hs
  · by_cases hdone : 16*p.R^2/p.ε ≤ s.2.1
    · simp only [cold, hdone, ite_true, hs, ite_true, debt, integral_const, probReal_univ, one_smul]
      exact le_rfl
    have hrun := lt_of_not_ge hdone
    let Q := confidence p
    let a := increment p s.2.1 v
    let G := gradient f (predictor p s)
    let d := s.2.2.2-u
    let U := fun ξ => GapStrongGrowth.energyIncrement Q a G (d-(32*Q*a) • G)
      (clip (p.R/(Q*a)) (m ξ))
    let c := energy p f u s + debt p k s.2.1-16*p.R^2
    obtain ⟨ha,_,_,hsmall,_⟩ := increment_bounds p hR h0 hQ hs.1 v
    change 0 < a at ha
    have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
    have ht : 0 ≤ tilt p := div_nonneg hq.le (by positivity)
    have hvg := norm_sub_norm_le G v
    rw [norm_sub_rev G v] at hvg
    have hsm : 512*Q*a*‖G‖ ≤ p.R := by
      change 8192*Q*a*‖v‖ ≤ p.R at hsmall
      change ‖v-G‖ ≤ ‖G‖/8 at hp
      nlinarith only [hsmall,mul_le_mul_of_nonneg_left (show ‖G‖ ≤ 2*‖v‖ by linarith [norm_nonneg G])
        (show 0 ≤ 512*Q*a by positivity),mul_nonneg (show 0 ≤ Q*a by positivity) (norm_nonneg v)]
    have hd : ‖d‖ ≤ 2*p.R := (norm_sub_le_norm_sub_add_norm_sub _ p.x0 _).trans (by linarith [hs.2])
    have hh := StrongGrowthSplitDrift.mirror_drift m hm hi hi2 G d hmean hraw hR hQ ha hd hsm
    have hu' : Integrable (fun ξ => Real.exp (tilt p*U ξ)) P ∧
        (∫ ξ, Real.exp (tilt p*U ξ) ∂P) ≤ 1 := by
      simpa only [U, tilt, Q, StrongGrowthSplitDrift.shifted_increment] using hh
    apply le_min hone
    have hdom (ξ : Ω) : risk p f u (k+1) (z ξ) ≤ Real.exp (tilt p*c)*Real.exp (tilt p*U ξ) := by
      have hzA : (z ξ).2.1 = s.2.1+a := by simp [z,cold,hdone,a]
      have hzv : ‖(z ξ).2.2.2-p.x0‖ ≤ p.R := by simp only [z,cold,hdone,ite_false]; apply project_mem _ hR.le
      have hvalid : 0 < (z ξ).2.1 ∧ ‖(z ξ).2.2.2-p.x0‖ ≤ p.R := ⟨hzA ▸ add_pos hs.1 ha,hzv⟩
      rw [risk,ite_eq_left hvalid, ← Real.exp_add, ← mul_add]
      apply (min_le_right _ _).trans
      apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ ht)
      have he := cold_step p u hg hcont hc h0 hR hQ hu hgs s hs.1 hrun v (m ξ) hp
      have hd' := debt_next p hR h0 hQ hs.1 k v G hp hrun
      change energy p f u (z ξ)+32*Q*a^2*‖G‖^2 ≤ energy p f u s+U ξ at he
      change debt p (k+1) (s.2.1+a) ≤ debt p k s.2.1 + 32*Q*a^2*‖G‖^2 at hd'
      rw [hzA]
      dsimp only [c]
      linarith
    have hbound := integral_mono hi' (hu'.1.const_mul (Real.exp (tilt p*c))) hdom
    rw [integral_const_mul] at hbound
    exact hbound.trans (by simpa using mul_le_mul_of_nonneg_left hu'.2 (Real.exp_pos (tilt p*c)).le)
  · exact hone

end OracleTemplate.StrongGrowthSplit
