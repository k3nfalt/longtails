import LongTails.Algorithms.PrivateLaplaceOutput
import LongTails.Proofs.PrivateDifferentialPrivacy
import LongTails.Proofs.Execution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open MeasureTheory Filter
open scoped ENNReal

namespace OracleTemplate.PrivateStochasticConvex

open LongTails.Setups.PrivateStochasticConvex
open OracleTemplate.PrivateLaplaceMechanism
open OracleTemplate.PrivateLaplaceOutput

noncomputable def outputLaw (p : Params) : ProbabilityMeasure (ℝ × ((k : ℕ) → Unit)) :=
  ⟨(noiseLaw p : Measure ℝ).prod (exactLaw : Measure ((k : ℕ) → Unit)), inferInstance⟩

lemma scale_pos {p : Params} (hp : spec.valid p) : 0 < scale p := by
  obtain ⟨hn, hG, hεdp, -⟩ := hp
  simp only [scale]
  positivity

lemma hasDerivAt_risk (p : Params) (I : Fin p.n → ℝ) (x : ℝ) :
    HasDerivAt (risk p I) (x - mean p I) x := by
  have h : HasDerivAt (fun y : ℝ => (y - mean p I) ^ 2 / 2) (x - mean p I) x := by
    have h1 : HasDerivAt (fun y : ℝ => y - mean p I) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (mean p I)
    have h2 := h1.pow 2
    have h3 := h2.div_const 2
    convert h3 using 1
    rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
    ring
  show HasDerivAt (fun y : ℝ => (y - mean p I) ^ 2 / 2) (x - mean p I) x
  exact h

lemma oracle_answer_eq {p : Params} {I : Fin p.n → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt (risk p I) (g x) x) : g 0 = -(mean p I) := by
  have h := (hg 0).unique (hasDerivAt_risk p I 0)
  simpa using h

lemma abs_mean_sub_le {p : Params} {I I' : Fin p.n → ℝ}
    (hne : ∃ i, ∀ j, j ≠ i → I j = I' j)
    (hI : ∀ i, |I i| ≤ p.G) (hI' : ∀ i, |I' i| ≤ p.G) (hn : 0 < p.n) :
    |mean p I - mean p I'| ≤ 2 * p.G / p.n := by
  obtain ⟨i, hi⟩ := hne
  have hsum : ∑ j, (I j - I' j) = I i - I' i := by
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    rw [hi j hj, sub_self]
  have hmn : mean p I - mean p I' = (1 / (p.n : ℝ)) * (I i - I' i) := by
    simp only [mean, ← mul_sub, ← Finset.sum_sub_distrib, hsum]
  have hbound : |I i - I' i| ≤ 2 * p.G := by
    have h1 : |I i - I' i| ≤ |I i| + |I' i| := by
      have h := abs_add_le (I i) (-(I' i))
      rw [show I i + -(I' i) = I i - I' i by ring, abs_neg] at h
      exact h
    linarith [hI i, hI' i]
  have hnp : (0 : ℝ) < (p.n : ℝ) := by exact_mod_cast hn
  calc |mean p I - mean p I'| = (1 / (p.n : ℝ)) * |I i - I' i| := by
        rw [hmn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p.n : ℝ))]
    _ ≤ (1 / (p.n : ℝ)) * (2 * p.G) := by
        exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * p.G / p.n := by field_simp

lemma execute_apply (p : Params) (O : Oracle ℝ ℝ 1) (g : ℝ → ℝ)
    (hans : ∀ (h : List ((Fin 1 × ℝ) × ℝ)) (q : Fin 1 × ℝ) (s : O.Seed h.length),
      O.answer h q s = g q.2)
    (z : ℝ) (u : (k : ℕ) → O.Seed k) :
    execute O (algorithm p) (fun _ => 1) z u = -(g 0) + z := by
  have h := execute_indexed_of_answer O (algorithm p) 1 z u (fun _ (q : Fin 1 × ℝ) => g q.2)
    (fun h q => hans h q (u h.length))
  simp only [Function.iterate_one] at h
  simpa [algorithm] using h

lemma successful_of_output {p : Params} (hp : spec.valid p) (I : Fin p.n → ℝ)
    (out : ℝ × ((k : ℕ) → Unit) → ℝ)
    (hout : out = fun ω => mean p I + ω.1) :
    spec.successful p I (fun ω => out ω) (outputLaw p) := by
  subst hout
  obtain ⟨hn, hG, hεdp, hε, hδ, hbnd⟩ := hp
  have hb : 0 < scale p := scale_pos ⟨hn, hG, hεdp, hε, hδ, hbnd⟩
  have : IsProbabilityMeasure (laplace (scale p)) := isProbabilityMeasure_laplace hb
  have hl : (exactLaw : Measure ((k : ℕ) → Unit)) = Measure.dirac (fun _ : ℕ => ()) := rfl
  have hPval : (outputLaw p : Measure (ℝ × ((k : ℕ) → Unit)))
      = (laplace (scale p)).map (fun z : ℝ => (z, (fun _ : ℕ => ()))) := by
    have hcoe : (outputLaw p : Measure (ℝ × ((k : ℕ) → Unit)))
        = (noiseLaw p : Measure ℝ).prod (exactLaw : Measure ((k : ℕ) → Unit)) := rfl
    rw [hcoe, noiseLaw_of_pos hb, hl]
    exact Measure.prod_dirac _
  have hInt : Integrable (fun ω : ℝ × ((k : ℕ) → Unit) => ω.1 ^ 2 / 2)
      (outputLaw p : Measure (ℝ × ((k : ℕ) → Unit))) := by
    rw [hPval]
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity)]
    rw [lintegral_map (f := fun ω : ℝ × ((k : ℕ) → Unit) => ENNReal.ofReal (ω.1 ^ 2 / 2))
      (g := fun z : ℝ => (z, (fun _ : ℕ => ()))) (by fun_prop) (by fun_prop)]
    calc ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2 / 2) ∂laplace (scale p)
        ≤ ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂laplace (scale p) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg z])
      _ = ENNReal.ofReal (2 * (scale p) ^ 2) := lintegral_sq_laplace hb
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hval : ∫ ω : ℝ × ((k : ℕ) → Unit), ω.1 ^ 2 / 2
      ∂(outputLaw p : Measure (ℝ × ((k : ℕ) → Unit))) = (scale p) ^ 2 := by
    rw [hPval]
    rw [integral_map (φ := fun z : ℝ => (z, (fun _ : ℕ => ())))
      (f := fun ω : ℝ × ((k : ℕ) → Unit) => ω.1 ^ 2 / 2) (by fun_prop) (by fun_prop)]
    rw [integral_div, integral_sq_laplace hb]
    ring
  have hscale_sq : (scale p) ^ 2 = 4 * p.G ^ 2 / ((p.n : ℝ) ^ 2 * p.εdp ^ 2) := by
    simp only [scale]
    field_simp
    ring
  refine ⟨?_, mean p I, ?_, ?_, ?_⟩
  · fun_prop
  · intro x _
    have h2 : 0 ≤ risk p I x := by
      simp only [risk]
      positivity
    have h1 : risk p I (mean p I) = 0 := by
      simp [risk]
    calc risk p I (mean p I) = 0 := h1
      _ ≤ risk p I x := h2
  · have hfun : (fun ω : ℝ × ((k : ℕ) → Unit) =>
        risk p I ((fun ω => mean p I + ω.1) ω) - risk p I (mean p I)) = fun ω => ω.1 ^ 2 / 2 := by
      funext ω
      simp only [risk]
      ring
    rw [hfun]
    exact hInt
  · have hfun : (fun ω : ℝ × ((k : ℕ) → Unit) =>
        risk p I ((fun ω => mean p I + ω.1) ω) - risk p I (mean p I)) = fun ω => ω.1 ^ 2 / 2 := by
      funext ω
      simp only [risk]
      ring
    rw [hfun]
    calc ∫ ω : ℝ × ((k : ℕ) → Unit), ω.1 ^ 2 / 2
          ∂(outputLaw p : Measure (ℝ × ((k : ℕ) → Unit))) = (scale p) ^ 2 := hval
      _ ≤ p.ε := by
          rw [hscale_sq]
          exact hbnd

lemma map_output_eq {p : Params} (hp : spec.valid p) (I : Fin p.n → ℝ)
    (out : ℝ × ((k : ℕ) → Unit) → ℝ)
    (hout : out = fun ω => mean p I + ω.1) :
    ((outputLaw p : Measure (ℝ × ((k : ℕ) → Unit))).map out)
      = (laplace (scale p)).map (fun z : ℝ => mean p I + z) := by
  subst hout
  obtain ⟨hn, hG, hεdp, hε, hδ, hbnd⟩ := hp
  have hb : 0 < scale p := scale_pos ⟨hn, hG, hεdp, hε, hδ, hbnd⟩
  have : IsProbabilityMeasure (laplace (scale p)) := isProbabilityMeasure_laplace hb
  have hl : (exactLaw : Measure ((k : ℕ) → Unit)) = Measure.dirac (fun _ : ℕ => ()) := rfl
  have hcoe : (outputLaw p : Measure (ℝ × ((k : ℕ) → Unit)))
      = (noiseLaw p : Measure ℝ).prod (exactLaw : Measure ((k : ℕ) → Unit)) := rfl
  rw [hcoe, noiseLaw_of_pos hb, hl, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

lemma dp_of_output {p : Params} (hp : spec.valid p) {I I' : Fin p.n → ℝ}
    (hne : spec.neighbouring p I I') (hbI : ∀ i, |I i| ≤ p.G) (hbI' : ∀ i, |I' i| ≤ p.G)
    (out out' : ℝ × ((k : ℕ) → Unit) → ℝ)
    (hout : out = fun ω => mean p I + ω.1)
    (hout' : out' = fun ω => mean p I' + ω.1) :
    DP p.εdp p.δ ((outputLaw p : Measure (ℝ × ((k : ℕ) → Unit))).map out)
      ((outputLaw p : Measure (ℝ × ((k : ℕ) → Unit))).map out') := by
  obtain ⟨hn, hG, hεdp, hε, hδ, hbnd⟩ := hp
  have hp' : spec.valid p := ⟨hn, hG, hεdp, hε, hδ, hbnd⟩
  have hb : 0 < scale p := scale_pos hp'
  rw [map_output_eq hp' I out hout, map_output_eq hp' I' out' hout']
  refine dp_shift hb ?_
  rw [div_le_iff₀ hb]
  have hmem : |mean p I - mean p I'| ≤ 2 * p.G / p.n := abs_mean_sub_le hne hbI hbI' hn
  have hsc : p.εdp * scale p = 2 * p.G / p.n := by
    simp only [scale]
    field_simp
  rw [hsc]
  exact hmem

theorem privateConvergence (budget : spec.Params → Fin spec.numOracles → ℕ)
    (hbudget : ∀ (p : spec.Params) (i : Fin spec.numOracles), budget p i = 1) :
    PrivateConvergence spec budget := by
  refine ⟨fun p => algorithm p, ?_⟩
  intro p hp I oracle hO
  obtain ⟨hbI, g, hg, hOeq⟩ := hO
  subst hOeq
  have hu : budget p = fun _ => 1 := funext fun i => hbudget p i
  have hg0 : g 0 = -(mean p I) := oracle_answer_eq hg
  have hout : (fun ω : ℝ × ((k : ℕ) → Unit) =>
      execute (exactOracle g) (algorithm p) (fun _ => 1) ω.1 ω.2)
      = fun ω => mean p I + ω.1 := by
    funext ω
    rw [execute_apply p (exactOracle g) g (fun h q s => rfl) ω.1 ω.2, hg0]
    ring
  rw [hu]
  refine ⟨?_, ?_⟩
  · exact successful_of_output hp I _ hout
  · intro I' oracle' hne hO'
    obtain ⟨hbI', g', hg', rfl⟩ := hO'
    have hg0' : g' 0 = -(mean p I') := oracle_answer_eq hg'
    have hout' : (fun ω : ℝ × ((k : ℕ) → Unit) =>
        execute (exactOracle g') (algorithm p) (fun _ => 1) ω.1 ω.2)
        = fun ω => mean p I' + ω.1 := by
      funext ω
      rw [execute_apply p (exactOracle g') g' (fun h q s => rfl) ω.1 ω.2, hg0']
      ring
    exact dp_of_output hp hne hbI hbI' _ _ hout hout'

end OracleTemplate.PrivateStochasticConvex
