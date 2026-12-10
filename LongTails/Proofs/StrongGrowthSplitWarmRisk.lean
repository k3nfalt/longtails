import LongTails.Proofs.StrongGrowthSplitRisk
import LongTails.Proofs.StrongGrowthSplitWarm
import LongTails.Proofs.StrongGrowthSplitConfidence

open MeasureTheory Set

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

noncomputable def warmRisk (p : Params) (f : Space p → ℝ) (u : Space p)
    (k : ℕ) (s : State p) : ℝ :=
  let x := s.2.2.1
  if ‖x-p.x0‖ ≤ p.R then
    if s.1 then baseRisk p + retention p ^ (horizon p-k)*(1+‖x-u‖^2/(4*p.R^2))
    else risk p f u 0 (warmState p false x)
  else 3

noncomputable def score (p : Params) (f : Space p → ℝ) (u : Space p) (s : ℕ × State p) : ℝ :=
  if s.1 < horizon p then warmRisk p f u s.1 s.2 else risk p f u (s.1-horizon p) s.2

lemma warmRisk_mem (p : Params) (f : Space p → ℝ) (u : Space p)
    (hR : 0 < p.R) (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R)
    (k : ℕ) (s : State p) : 0 ≤ warmRisk p f u k s ∧ warmRisk p f u k s ≤ 3 := by
  have hγ := retention_mem p hR
  have hβ : baseRisk p ≤ 1 := Real.exp_le_one_iff.mpr (by change -13*confidence p/64 ≤ 0; linarith)
  unfold warmRisk
  dsimp only
  split_ifs with hx hflag
  · have hx' : ‖s.2.2.1-u‖ ≤ 2*p.R := (norm_sub_le_norm_sub_add_norm_sub _ p.x0 _).trans (by linarith)
    have hdiv : ‖s.2.2.1-u‖^2/(4*p.R^2) ≤ 1 := (div_le_one (by positivity)).mpr (by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx' 2])
    have hh : retention p^(horizon p-k) ≤ 1 := pow_le_one₀ hγ.1 hγ.2
    have hb := Real.exp_pos (-13*confidence p/64)
    constructor
    · exact add_nonneg hb.le (mul_nonneg (pow_nonneg hγ.1 _) (by positivity))
    · nlinarith only [hβ,hdiv,mul_le_mul_of_nonneg_right hh
        (show 0 ≤ 1+‖s.2.2.1-u‖^2/(4*p.R^2) by positivity)]
  · exact ⟨(risk_mem ..).1, (risk_mem ..).2.trans (by norm_num)⟩
  · norm_num

lemma measurable_score (p : Params) {f : Space p → ℝ} (hf : Measurable f) (u : Space p) :
    Measurable (score p f u) := by
  unfold score warmRisk
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_const) _
    (measurable_risk p hf u (by fun_prop) measurable_snd)
  apply Measurable.ite (measurableSet_le ((measurable_snd.snd.snd.fst).sub_const p.x0).norm measurable_const)
    _ measurable_const
  apply Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const) (by fun_prop)
    (measurable_risk p hf u measurable_const (by fun_prop))

lemma score_mem (p : Params) (f : Space p → ℝ) (u : Space p)
    (hR : 0 < p.R) (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R)
    (s : ℕ × State p) : 0 ≤ score p f u s ∧ score p f u s ≤ 3 := by
  unfold score
  split_ifs
  · exact warmRisk_mem p f u hR hQ hu _ _
  · exact ⟨(risk_mem ..).1, (risk_mem ..).2.trans (by norm_num)⟩

lemma score_warm_bound (p : Params) (f : Space p → ℝ) (u : Space p) (hR : 0 < p.R)
    (k : ℕ) (hk : k ≤ horizon p) (flag : Bool) (x : Space p) :
    score p f u (k,warmState p flag x) ≤ warmRisk p f u k (warmState p flag x) := by
  unfold score
  dsimp only
  split_ifs with h
  · rfl
  have he : k = horizon p := by omega
  subst k
  simp only [Nat.sub_self]
  by_cases hx : ‖x-p.x0‖ ≤ p.R
  · cases flag
    · simp [warmRisk,warmState,hx]
    · apply (risk_mem ..).2.trans
      simp only [warmRisk,warmState,hx,ite_true,Nat.sub_self,pow_zero,one_mul]
      have hb : 0 ≤ baseRisk p := (Real.exp_pos _).le
      have hd := div_nonneg (sq_nonneg ‖x-u‖) (show 0 ≤ 4*p.R^2 by positivity)
      linarith
  · simpa only [warmRisk,warmState,hx,ite_false] using
      ((risk_mem p f u 0 (warmState p flag x)).2.trans (by norm_num : (1:ℝ) ≤ 3))

lemma warm_accepted (p : Params) {f : Space p → ℝ} (u : Space p)
    (hg : ∀ x, HasGradientAt f (gradient f x) x) (hc : ConvexOn ℝ univ f)
    (h0 : 0 < p.L0) (hR : 0 < p.R) (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R)
    (x v : Space p) (hx : ‖x-p.x0‖ ≤ p.R)
    (hp : ‖v-gradient f x‖ ≤ ‖gradient f x‖/8) (hv : ‖v‖ ≤ threshold p) :
    risk p f u 0 (warmState p false x) ≤ baseRisk p := by
  have hI : 0 < initialWeight p := by unfold initialWeight; positivity
  have hx' : ‖x-u‖ ≤ 2*p.R := (norm_sub_le_norm_sub_add_norm_sub _ p.x0 _).trans (by linarith)
  have hgap := warm_gap p hg hc h0 hR u x v hx' hp hv
  have hvalid : 0 < (warmState p false x).2.1 ∧ ‖(warmState p false x).2.2.2-p.x0‖ ≤ p.R := ⟨hI,hx⟩
  rw [risk, ite_eq_left hvalid]
  apply (min_le_right _ _).trans
  apply Real.exp_le_exp.mpr
  change confidence p/(64*p.R^2)*(initialWeight p*(f x-f u)+‖x-u‖^2/2+debt p 0 (initialWeight p)-16*p.R^2) ≤ _
  rw [debt_zero, add_zero]
  have he : initialWeight p*(f x-f u)+‖x-u‖^2/2-16*p.R^2 ≤ -13*p.R^2 := by
    nlinarith only [hgap,pow_le_pow_left₀ (norm_nonneg _) hx' 2]
  have hq : 0 ≤ confidence p := by linarith
  apply (mul_le_mul_of_nonneg_left he (div_nonneg hq (by positivity))).trans
  apply le_of_eq
  field_simp

end OracleTemplate.StrongGrowthSplit
