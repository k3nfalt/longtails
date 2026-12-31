import LongTails.Proofs.PowerMarginPanelExpect

open MeasureTheory ProbabilityTheory Real Finset

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginPrefix PowerMarginErosion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

namespace Experiment

variable (T : Experiment E n) {f : Tape n → E × E → ℝ} {s b a : ℝ}

def Moment (s a : ℝ) (f : Tape n → E × E → ℝ) :=
  ∀ (t : Tape n) (B : E), (∫ Z, exp (f t (normer s • B, (normer s)⁻¹ • B +
    (s/normer s) • Z)-a) ∂stdGaussian E) ≤ 1

lemma conditional_bound (hf : ∀ t, Light (f t)) (hm : Moment s a f) (B : E) :
    (∫ Z, T.reference f a (normer s • B, (normer s)⁻¹ • B + (s/normer s) • Z)
      ∂stdGaussian E) ≤ 1 := by
  let p (Z : E) := (normer s • B, (normer s)⁻¹ • B + (s/normer s) • Z)
  have hi (t : Tape n) : Integrable (fun Z => exp (f t (p Z)-a)) (stdGaussian E) := by
    have h := (hf t).comp (show Measurable p from by unfold p; fun_prop)
    obtain ⟨C,hc⟩ := h.bound
    exact Light.integrable ⟨(h.meas.sub_const _).exp,fun Z => (exp_pos _).le,exp (C-a),
      fun Z => exp_le_exp.mpr (sub_le_sub (hc Z) le_rfl)⟩
  unfold reference
  rw [integral_finsetSum _ fun t _ => (hi t).const_mul ((T.law (normer s • B)).mass n t)]
  simp_rw [integral_const_mul]
  exact (sum_le_sum fun t _ => mul_le_of_le_one_right ((T.law _).pos _ _) (hm t B)).trans_eq
    ((T.law _).total n le_rfl)

omit [BorelSpace E] in
lemma inside {g : E × E → ℝ} (hg : Light g) {F : E × E → E × E} (hF : Measurable F) :
    Integrable (fun G => ∫ W, g (F (G,W)) ∂stdGaussian E) (stdGaussian E) :=
  ((hg.comp hF).integrable (μ:=(stdGaussian E).prod (stdGaussian E))).integral_prod_left

lemma average (hc : T.Cost s b) (hf : ∀ t, Light (f t)) (hm : Moment s a f) :
    (∫ G, ∫ W, T.truth f (G-s • W,G) ∂stdGaussian E ∂stdGaussian E) ≤ a+n*b := by
  have hi := inside (T.truth_light hf)
    (show Measurable (fun p : E × E => (p.1-s • p.2,p.1)) from by fun_prop)
  have hj := inside (T.reference_light hf a)
    (show Measurable (fun p : E × E => (p.1-s • p.2,p.1)) from by fun_prop)
  have h₁ := (integrable_const (μ:=stdGaussian E) (a-1)).add hj
  have h₂ := integrable_const (μ:=stdGaussian E) (n*b)
  have he := integral_mono hi (h₁.add h₂) (T.local_cost hc hf a)
  rw [integral_add' h₁ h₂,integral_add' (integrable_const _) hj,turn_mean s (T.reference_light hf a)] at he
  have hk := inside (T.reference_light hf a)
    (show Measurable (fun p : E × E => (normer s • p.1, (normer s)⁻¹ • p.1 + (s/normer s) • p.2))
      from by fun_prop)
  have hz := integral_mono hk (integrable_const (1:ℝ)) (T.conditional_bound hf hm)
  simp only [integral_const,probReal_univ,one_smul] at he hz
  linarith only [he,hz]

end Experiment

end LongTails.Proofs.PowerMarginPanel
