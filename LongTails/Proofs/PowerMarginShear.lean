import LongTails.Proofs.PowerMarginStein

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginShear

open PowerMarginStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Test (v : E) (f d : E → ℝ) : Prop :=
  ∃ D : E → E →L[ℝ] ℝ, (∀ x, HasFDerivAt f (D x) x) ∧
    (∀ x, D x v = d x) ∧ Continuous d ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B ∧ ‖d x‖ ≤ B

variable {v : E} {f g d e : E → ℝ}

lemma Test.cont (hf : Test v f d) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf.choose_spec.1 x).continuousAt

lemma Test.mul (hf : Test v f d) (hg : Test v g e) :
    Test v (fun x => f x * g x) (fun x => d x * g x + f x * e x) := by
  have h₁ := hf.cont
  have h₂ := hg.cont
  obtain ⟨D,hd,hv,hc,B,hB⟩ := hf
  obtain ⟨F,he,hw,ht,C,hC⟩ := hg
  refine ⟨fun x => f x • F x + g x • D x, fun x => (hd x).mul (he x), fun x => ?_,
    by fun_prop, 2*(B*C), fun x => ?_⟩
  · change f x * F x v + g x * D x v = _
    rw [hv,hw]
    ring
  obtain ⟨hfa, hda⟩ := hB x
  obtain ⟨hga, hea⟩ := hC x
  have hfg : ‖f x * g x‖ ≤ B*C :=
    (norm_mul_le _ _).trans (mul_le_mul hfa hga (norm_nonneg _) ((norm_nonneg _).trans hfa))
  have hdg : ‖d x * g x‖ ≤ B*C :=
    (norm_mul_le _ _).trans (mul_le_mul hda hga (norm_nonneg _) ((norm_nonneg _).trans hfa))
  have hfe : ‖f x * e x‖ ≤ B*C :=
    (norm_mul_le _ _).trans (mul_le_mul hfa hea (norm_nonneg _) ((norm_nonneg _).trans hfa))
  constructor
  · linarith only [hfg,norm_nonneg (f x*g x)]
  · exact (norm_add_le _ _).trans (by linarith only [hdg,hfe])

lemma Test.fixed (hf : Test v f d) (hg : Test v g (fun _ => 0)) :
    Test v (fun x => f x * g x) (fun x => d x * g x) := by
  simpa only [mul_zero,add_zero] using hf.mul hg

lemma Test.ridge {a : E} (h : ⟪a,v⟫ = 0) (b : ℝ) {L : ℝ → ℝ}
    (hd : Differentiable ℝ L) {B : ℝ} (hb : ∀ z, ‖L z‖ ≤ B) :
    Test v (fun x => L (⟪a,x⟫ + b)) (fun _ => 0) := by
  refine ⟨fun x => deriv L (⟪a,x⟫ + b) • innerSL ℝ a, fun x => ?_, fun x => ?_,
    continuous_const, B, fun _ => ⟨hb _,by simpa using (norm_nonneg _).trans (hb 0)⟩⟩
  · exact (hd _).hasDerivAt.comp_hasFDerivAt x ((innerSL ℝ a).hasFDerivAt.add_const b)
  change deriv L (⟪a,x⟫ + b) * ⟪a,v⟫ = _
  rw [h,mul_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma paired (hf : Test v f d) (u : E) :
    (∫ x, (⟪v,x⟫ * ⟪u,x⟫ - ⟪u,v⟫) * f x ∂stdGaussian E) =
      ∫ x, ⟪u,x⟫ * d x ∂stdGaussian E := by
  let μ := stdGaussian E
  have hfc : AEStronglyMeasurable f μ := hf.cont.aestronglyMeasurable
  obtain ⟨D,hd,hv,hc,B,hB⟩ := hf
  have hfb := ae_of_all μ (fun x => (hB x).1)
  have hib := ae_of_all μ (fun x => (hB x).2)
  have hif := Integrable.of_bound hfc B hfb
  have hm (a : E) : MemLp (fun x => ⟪a,x⟫) 2 μ := IsGaussian.memLp_two_id.const_inner a
  have hi := (hm u).integrable (by norm_num)
  let H (x : E) := ⟪u,x⟫ • D x + f x • innerSL ℝ u
  have he (x : E) : H x v = ⟪u,x⟫ * d x + ⟪u,v⟫ * f x := by
    change ⟪u,x⟫ * D x v + f x * ⟪u,v⟫ = _
    rw [hv,mul_comm (f x)]
  have h₁ := hi.mul_bdd hfc hfb
  have h₂ := hi.mul_bdd hc.aestronglyMeasurable hib
  have h₃ := ((hm v).integrable_mul (hm u)).mul_bdd hfc hfb
  have h₄ := hif.const_mul ⟪u,v⟫
  have hst := stein v (D := H) (f := fun x => ⟪u,x⟫ * f x)
    (fun x => (innerSL ℝ u).hasFDerivAt.mul (hd x)) h₁
    (by simp_rw [he]; exact h₂.add h₄) (by simp_rw [← mul_assoc]; exact h₃)
  simp_rw [he, ← mul_assoc] at hst
  rw [integral_add h₂ h₄] at hst
  simp_rw [sub_mul]
  simp only [Pi.mul_apply] at h₃
  unfold μ at h₃ h₄ hst
  rw [integral_sub h₃ h₄, ← hst, add_sub_cancel_right]

lemma transport (u a b : E) (s : ℝ) (hu : ⟪u,a⟫ = 0)
    {L G q : E → ℝ} (hL : Test (b - s • a) L (fun x => -(s * q x) * L x))
    (hG : Test (b - s • a) G (fun _ => 0)) :
    (∫ x, (⟪b,x⟫ * ⟪u,x⟫ - ⟪u,b⟫) * (L x * G x) ∂stdGaussian E) =
      s * ∫ x, ⟪u,x⟫ * (⟪a,x⟫ - q x) * (L x * G x) ∂stdGaussian E := by
  let F := fun x => L x * G x
  have hf := hL.fixed hG
  have he := paired hf u
  have hm (v : E) : MemLp (fun x => ⟪v,x⟫) 2 (stdGaussian E) :=
    IsGaussian.memLp_two_id.const_inner v
  have hfm : AEStronglyMeasurable F (stdGaussian E) := hf.cont.aestronglyMeasurable
  obtain ⟨_,_,_,hc,B,hB⟩ := hf
  have hb := ae_of_all (stdGaussian E) (fun x => (hB x).1)
  have hi := (((hm b).integrable_mul (hm u)).sub (integrable_const ⟪u,b⟫)).mul_bdd hfm hb
  have hj := ((hm u).integrable_mul (hm a)).mul_bdd hfm hb
  have hk := ((hm u).integrable (by norm_num)).mul_bdd hc.aestronglyMeasurable
    (ae_of_all _ fun x => (hB x).2)
  simp only [F,Pi.sub_apply,Pi.mul_apply] at hi hj
  simp_rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hu,mul_zero,
    sub_zero,show ∀ x : E, (⟪b,x⟫ - s * ⟪a,x⟫) * ⟪u,x⟫ - ⟪u,b⟫ =
      (⟪b,x⟫ * ⟪u,x⟫ - ⟪u,b⟫) - s * (⟪u,x⟫ * ⟪a,x⟫) from by intro x; ring,
    show ∀ x y z : ℝ, (x - s*y)*z = x*z - s*(y*z) from by intros; ring] at he
  rw [integral_sub hi (hj.const_mul s),sub_eq_iff_eq_add] at he
  rw [he,← integral_add hk (hj.const_mul s), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end LongTails.Proofs.PowerMarginShear
