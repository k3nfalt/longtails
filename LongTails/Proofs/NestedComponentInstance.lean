import LongTails.Proofs.NestedComponentGeometry
import LongTails.Proofs.ComponentHessianInstance
import LongTails.Proofs.GdConvex
import LongTails.Setups.StrongFiniteSumHessian

namespace LongTails.Proofs.NestedComponentInstance

open scoped RealInnerProductSpace
open LongTails.Setups.StrongFiniteSumHessian
open LongTails.Setups.ConvexFiniteSumMeanSquareHessian (Instance Point objective)
open NestedComponentGeometry ComponentHessianLocalization ThirdOrderAffineCalculus
open FullGeneralizedSmoothZeroQuery ComponentHessianInstance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {n : ℕ} {μ H r : ℝ} {c : E} {f : Fin n → E → ℝ}

lemma variation (h : Ready μ H c r f) (_hH : 0 < H) (x y : E) :
    ∑ i, ‖fderiv ℝ (gradient (f i)) x - fderiv ℝ (gradient (f i)) y‖^2 ≤
      n * H^2 * ‖x-y‖^2 := by
  obtain ⟨j,hj⟩ := h.bounds x
  obtain ⟨l,hl⟩ := h.bounds y
  let D := Real.sqrt n * H / 2 * ‖x-y‖
  calc
    _ ≤ ∑ i : Fin n, ((if i = j then D^2 else 0) + (if i = l then D^2 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := pow_le_pow_left₀ (norm_nonneg _)
        (segment_bound (h.smooth i) x y (fun z => ((h.bounds z).choose_spec i).2.2 (x-y))) 2
      change _ ≤ D^2 at hb
      by_cases h₁ : i = j
      · rw [ite_eq_left h₁]
        exact hb.trans (le_add_of_nonneg_right (by split <;> positivity))
      rw [ite_eq_right h₁, zero_add]
      by_cases h₂ : i = l
      · rw [ite_eq_left h₂]
        exact hb
      rw [ite_eq_right h₂, (hj i).1 h₁, (hl i).1 h₂, sub_self, norm_zero]
      norm_num
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, D]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [show 0 ≤ (n:ℝ)*H^2*‖x-y‖^2 by positivity]

noncomputable def total (f : Fin n → E → ℝ) (x : E) := ∑ i, f i x

omit [FiniteDimensional ℝ E] in
lemma total_smooth (h : Ready μ H c r f) : ContDiff ℝ 3 (total f) :=
  ContDiff.sum (fun i _ => h.smooth i)

lemma curved (h : Ready μ H c r f) (x v : E) :
    n*μ*‖v‖^2 ≤ ⟪fderiv ℝ (gradient (total f)) x v,v⟫ := by
  obtain ⟨j,hj⟩ := h.bounds x
  have hi (i : Fin n) :
      2*μ*‖v‖^2 - (if i = j then (n:ℝ)*μ*‖v‖^2 else 0) ≤
        ⟪fderiv ℝ (gradient (f i)) x v,v⟫ := by
    by_cases h₀ : i = j
    · let A := fderiv ℝ (gradient (f i)) x - (2*μ) • ContinuousLinearMap.id ℝ E
      have hu := (abs_real_inner_le_norm (A v) v).trans
        (mul_le_mul_of_nonneg_right ((A.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hj i).2.1 (norm_nonneg v))) (norm_nonneg v))
      rw [ite_eq_left h₀]
      simp only [A, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hu
      linarith [(abs_le.mp hu).1]
    · simp [(hj i).1 h₀, h₀, real_inner_smul_left]
  unfold total
  rw [sum_hessian _ (fun i _ => h.smooth i), sum_apply, sum_inner]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
  linarith

lemma residual_convex (h : Ready μ H c r f) :
    ConvexOn ℝ Set.univ (fun x => total f x - quadratic (n*μ) 0 x) := by
  have hq := RelativeHessianGuard.quadratic_smooth (E := E) (n*μ)
  apply convex_of_curvature ((total_smooth h).sub hq)
  intro x v
  rw [difference_hessian (total_smooth h) hq, quad_hessian, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (curved h x v)

lemma gap (h : Ready μ H c r f) (hr : 0 < r) (x : E) :
    (n:ℝ)*μ / 2 * ‖x-c‖^2 ≤ total f x - total f c := by
  have hq := RelativeHessianGuard.quadratic_smooth (E := E) (n*μ)
  have hg := OracleTemplate.Gradient.convex_support (residual_convex h)
    (fun y => (((total_smooth h).sub hq).differentiable (by norm_num) y).hasGradientAt) c x
  have hc : gradient (total f) c = 0 := by
    unfold total
    rw [sum_gradient _ (fun i _ => h.smooth i), (h.core c (by simp; positivity)).1]
    simp
  rw [difference_gradient (total_smooth h) hq, hc, RelativeHessianGuard.quadratic_gradient,
    zero_sub, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm x c] at hg
  simp only [quadratic, sub_zero] at hg
  rw [norm_sub_sq_real]
  linarith

lemma admissible {p : Params} (hn : 0 < p.n) (hm : 0 < p.μ) (hH : 0 < p.H)
    (I : Instance p.toParams) (hr : 0 < r) (h : Ready p.μ p.H I.xstar r I.f)
    (hR : ‖I.xstar‖ ≤ p.R) :
    spec.admissible p I (exactOracle I) ∧
    ∀ x, p.μ/2*‖x-I.xstar‖^2 ≤ objective I x - objective I I.xstar := by
  have hn' : (0:ℝ) < p.n := by exact_mod_cast hn
  have hg (x) : p.μ/2*‖x-I.xstar‖^2 ≤ objective I x - objective I I.xstar := by
    change _ ≤ total I.f x / p.n - total I.f I.xstar / p.n
    rw [← sub_div, le_div_iff₀ hn']
    linarith [gap h hr x]
  have hc : ConvexOn ℝ Set.univ (fun x => objective I x - p.μ / 2 * ‖x‖ ^ 2) := by
    have hres := (residual_convex h).smul (inv_nonneg.mpr hn'.le)
    convert hres using 1
    funext x
    simp only [objective, total, quadratic, sub_zero, smul_eq_mul]
    field_simp
  refine ⟨⟨⟨fun i => (h.smooth i).of_le (by norm_num), ?_, variation h hH,
    hR, fun x => sub_nonneg.mp (le_trans (by positivity) (hg x)), fun _ _ _ _ => rfl⟩, hc⟩, hg⟩
  have hsum := hc.add (quadratic_convex p.μ hm.le 0)
  simpa only [Pi.add_def, quadratic, sub_zero, sub_add_cancel] using hsum

end LongTails.Proofs.NestedComponentInstance
