import LongTails.Setups.StrongFiniteSumHessian
import LongTails.Proofs.ComponentHessianExecution
import LongTails.Proofs.ComponentHessianInitialization
import LongTails.Proofs.ComponentHessianTuning
import LongTails.Proofs.NestedComponentGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LongTails.Proofs.StrongComponentReduction

open OracleTemplate MeasureTheory LongTails.Setups
open ConvexFiniteSumMeanSquareHessian (Instance Point Reply objective)
open ComponentHessianAveraging FullGeneralizedSmoothZeroQuery
open RelativeHessianOracle (jet)

variable {p : StrongFiniteSumHessian.Params}

def Failure (p : StrongFiniteSumHessian.Params) (A : Method p.toParams) (b : Fin 1 → ℕ) : Prop :=
  ∃ (J : Instance p.toParams) (O : Oracle (Fin p.n × Point p.toParams) (Reply p.toParams)),
    StrongFiniteSumHessian.spec.admissible p J O ∧
    ¬ StrongFiniteSumHessian.spec.successful p J
      (fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩

noncomputable abbrev relaxed (p : StrongFiniteSumHessian.Params) :
    ConvexFiniteSumMeanSquareHessian.Params :=
  {p.toParams with ε := p.ε + p.μ * p.R^2}

noncomputable def simulate (p : StrongFiniteSumHessian.Params) (A : Method p.toParams) :
    Method (relaxed p) :=
  { A with update := fun s v => A.update s (v + jet (quadratic p.μ 0) (A.query s).2.2) }

lemma regularized_jet {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (μ : ℝ) (x : E) :
    jet (fun y => f y + quadratic μ 0 y) x = jet f x + jet (quadratic μ 0) x := by
  have hq : ContDiff ℝ 2 (quadratic μ (0 : E)) :=
    (RelativeHessianGuard.quadratic_smooth _).of_le (by norm_num)
  have hg : gradient (fun y => f y + quadratic μ 0 y) =
      fun y => gradient f y + gradient (quadratic μ 0) y := by
    funext y
    have h := ((hf.differentiable (by norm_num) y).hasFDerivAt).add
      ((hq.differentiable (by norm_num) y).hasFDerivAt)
    change gradient (f + quadratic μ 0) y = _
    simp only [gradient, h.fderiv, map_add]
  have hd {g : E → ℝ} (h : ContDiff ℝ 2 g) : Differentiable ℝ (gradient g) := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp h).2.2
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp h₁).differentiable
      (by norm_num)
  unfold jet
  rw [hg]
  change (_, _, fderiv ℝ (gradient f + gradient (quadratic μ 0)) x) = _
  rw [((hd hf x).hasFDerivAt.add (hd hq x).hasFDerivAt).fderiv]
  rfl

lemma transfer (hn : 0 < p.n) (hm : 0 < p.μ) (A : Method p.toParams) (b : Fin 1 → ℕ)
    (h : ∃ (I : Instance (relaxed p)) (O : Oracle (Fin p.n × Point p.toParams) (Reply p.toParams)),
      ConvexFiniteSumMeanSquareHessian.spec.admissible (relaxed p) I O ∧
      ¬ ConvexFiniteSumMeanSquareHessian.spec.successful (relaxed p) I
        (fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O (simulate p A) b s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩) : Failure p A b := by
  obtain ⟨I,O,⟨hf,hc,hH,hR,hmin,ha⟩,hfail⟩ := h
  let q : Point p.toParams → ℝ := quadratic p.μ 0
  have hq : ContDiff ℝ 2 q := (RelativeHessianGuard.quadratic_smooth _).of_le (by norm_num)
  let F := fun x => objective I x + q x
  have hcF : Continuous F :=
    ((continuous_finsetSum Finset.univ fun i _ => (hf i).continuous).div_const _).add hq.continuous
  have hball : I.xstar ∈ Metric.closedBall (0 : Point p.toParams) p.R := by simpa using hR
  obtain ⟨z,hz,hzmin⟩ := (isCompact_closedBall (0 : Point p.toParams) p.R).exists_isMinOn
    ⟨_,hball⟩ hcF.continuousOn
  have hglobal (x) : F z ≤ F x := by
    by_cases hx : x ∈ Metric.closedBall (0 : Point p.toParams) p.R
    · exact hzmin hx
    refine (hzmin hball).trans (add_le_add (hmin x) ?_)
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp only [q, quadratic, sub_zero]
    have hr : ‖I.xstar‖ ≤ ‖x‖ := hR.trans hx.le
    gcongr
  let J : Instance p.toParams := ⟨fun i x => I.f i x + q x,z⟩
  let U : Oracle (Fin p.n × Point p.toParams) (Reply p.toParams) :=
    {O with answer := fun _ a _ => jet (J.f a.2.1) a.2.2}
  have hn' : (0 : ℝ) < p.n := by exact_mod_cast hn
  have he : objective J = F := by
    funext x
    simp only [objective, J, F, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, relaxed]
    field_simp
  have hj (i x) : jet (J.f i) x = jet (I.f i) x + jet q x := regularized_jet (hf i) _ x
  have hh (i x) : fderiv ℝ (gradient (J.f i)) x = fderiv ℝ (gradient (I.f i)) x +
      p.μ • ContinuousLinearMap.id ℝ (Point p.toParams) := by
    rw [← NestedComponentGeometry.quad_hessian p.μ x]
    exact congrArg (fun v : Reply p.toParams => v.2.2) (hj i x)
  refine ⟨J,U,⟨⟨fun i => (hf i).add hq, ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩, ?_⟩, ?_⟩
  · rw [he]
    exact hc.add (quadratic_convex p.μ hm.le 0)
  · intro x y
    simp only [hh, add_sub_add_right_eq_sub]
    exact hH x y
  · simpa [J] using hz
  · rw [he]
    exact hglobal
  · rw [he]
    simpa only [F, q, quadratic, sub_zero, add_sub_cancel_right] using
      (show ConvexOn ℝ Set.univ (fun x => objective I x) from hc)
  · intro hs
    apply hfail
    have hb : b = fun _ : Fin 1 => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
    have hout : (fun s : A.Seed × ((k : ℕ) → O.Seed k) =>
        execute O (simulate p A) b s.1 s.2) =
        (fun s : A.Seed × ((k : ℕ) → U.Seed k) => execute U A b s.1 s.2) := by
      funext s
      rw [hb, execute_eq_of_answer_eq O (fun a => jet (I.f a.1) a.2)
          (fun k a seed => ha k seed a.1 a.2),
          execute_eq_of_answer_eq U (fun a => jet (J.f a.1) a.2) (fun _ _ _ => rfl)]
      refine (execute_iterate (fun a => jet (I.f a.1) a.2) (simulate p A) (b 0) s.1).trans ?_
      refine Eq.trans ?_ (execute_iterate (fun a => jet (J.f a.1) a.2) A (b 0) s.1).symm
      simp only [simulate, hj, q]
    rw [hout]
    obtain ⟨hmo,hi,hs⟩ := hs
    let P : ProbabilityMeasure (A.Seed × ((k : ℕ) → U.Seed k)) :=
      ⟨(A.law : Measure _).prod (U.law : Measure _), inferInstance⟩
    let out := fun s : A.Seed × ((k : ℕ) → U.Seed k) => execute U A b s.1 s.2
    let g := fun s => objective J (out s) - objective J J.xstar
    let l := fun s => objective I (out s) - objective I I.xstar
    have hl (s) : l s ≤ g s + p.μ * p.R^2 := by
      have hu : q I.xstar ≤ p.μ * p.R^2 := by
        simp only [q, quadratic, sub_zero]
        have hr : ‖I.xstar‖ ≤ p.R := hR
        gcongr
        linarith
      have hq0 : 0 ≤ q (out s) := quadratic_nonneg _ hm.le _ _
      unfold g l
      rw [he]
      change _ ≤ F (out s) - F z + _
      have hbest := hglobal I.xstar
      unfold F at *
      linarith
    have hi' : Integrable (fun s => g s + p.μ * p.R^2) (P : Measure _) :=
      hi.add (integrable_const _)
    have hil : Integrable l (P : Measure _) := by
      apply hi'.mono' _ (Filter.Eventually.of_forall fun s => ?_)
      · have hfo : Continuous (objective I) :=
          (continuous_finsetSum Finset.univ fun i _ => (hf i).continuous).div_const _
        let _ : MeasurableSpace (Point p.toParams) := WithLp.measurableSpace 2 _
        exact ((hfo.measurable.comp hmo).sub_const _).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (show 0 ≤ l s from sub_nonneg.mpr (hmin _))]
        exact hl s
    refine ⟨hmo,hil,(integral_mono hil hi' hl).trans ?_⟩
    rw [integral_add (show Integrable g (P : Measure _) from hi) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact add_le_add_left hs _

end LongTails.Proofs.StrongComponentReduction
