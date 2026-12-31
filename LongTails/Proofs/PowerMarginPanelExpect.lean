import LongTails.Proofs.PowerMarginPanelExperiment

open MeasureTheory ProbabilityTheory Real Finset

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginPrefix PowerMarginErosion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

namespace Experiment

variable (T : Experiment E n) {f : Tape n → E × E → ℝ} {s b a : ℝ}

noncomputable def truth (f : Tape n → E × E → ℝ) (p : E × E) :=
  ∑ t, (T.law p.2).mass n t * f t p

noncomputable def reference (f : Tape n → E × E → ℝ) (a : ℝ) (p : E × E) :=
  ∑ t, (T.law p.1).mass n t * exp (f t p-a)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma truth_light (hf : ∀ t, Light (f t)) : Light (T.truth f) :=
  light_sum fun t => light_times ((T.mass t).comp measurable_snd) (hf t)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma reference_light (hf : ∀ t, Light (f t)) (a : ℝ) : Light (T.reference f a) := by
  apply light_sum
  intro t
  refine light_times ((T.mass t).comp measurable_fst) ?_
  obtain ⟨C,h⟩ := (hf t).bound
  exact ⟨((hf t).meas.sub_const _).exp,fun p => (exp_pos _).le,
    exp (C-a),fun p => exp_le_exp.mpr (sub_le_sub (h p) le_rfl)⟩

lemma local_cost (hc : T.Cost s b) (hf : ∀ t, Light (f t)) (a : ℝ) (G : E) :
    (∫ W, T.truth f (G-s • W,G) ∂stdGaussian E) ≤
      a-1+(∫ W, T.reference f a (G-s • W,G) ∂stdGaussian E)+n*b := by
  have hi := ((T.reference_light hf a).comp
    (show Measurable (fun W => (G-s • W,G)) from by fun_prop)).integrable (μ:=stdGaussian E)
  have hj := (light_sum fun i => T.stage_light s G i).integrable (μ:=stdGaussian E)
  have h := (integrable_const (μ:=stdGaussian E) (a-1)).add hi
  have ht := ((T.truth_light hf).comp
    (show Measurable (fun W => (G-s • W,G)) from by fun_prop)).integrable (μ:=stdGaussian E)
  have he := integral_mono ht (h.add hj) (fun W =>
    shift_total (T.safe G) (T.safe (G-s • W)) (fun t => f t (G-s • W,G)) a)
  rw [integral_add' h hj,integral_add' (integrable_const _) hi] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  exact he.trans (add_le_add le_rfl (T.total_cost hc G))

end Experiment

end LongTails.Proofs.PowerMarginPanel
