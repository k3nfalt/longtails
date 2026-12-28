import LongTails.Proofs.MarkovOmissionRefresh
import LongTails.Proofs.AbcHardContinuity
import LongTails.Setups.MarkovSmoothNonconvex

open MeasureTheory OracleTemplate

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction AbcHardOracle AbcHardContinuity PolynomialMixingLowerBound
open LongTails.Setups.MarkovSmoothNonconvex (Params spec)
open LongTails.Setups.HeavyTailedMarkovSmoothAndConvex (pathLaw)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

variable {d n M D : ℕ} (A : Layout d (n+1) M D) (w : Word (n+1) M D)
  (S : Scale) (x0 : Space d)

noncomputable def loss (x : Space d) :=
  objective S A.anchor ((rotation A w).symm x0) ((rotation A w).symm x)

lemma loss_deriv (x : Space d) :
    HasGradientAt (loss A w S x0) ((S.a/S.lam) • force A w (toUnit S x0 x)) x := by
  let R := rotation A w
  have hd := (objective_hasGradientAt S A.anchor (R.symm x0) (R.symm x)).hasFDerivAt.comp x
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd using 1
  · rfl
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, force,
      LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.coe_comp, Function.comp_apply,
      objGrad, toUnit, map_smul, map_sub, smul_apply, smul_eq_mul]
    rfl

lemma loss_grad (x : Space d) :
    gradient (loss A w S x0) x = (S.a/S.lam) • force A w (toUnit S x0 x) :=
  (loss_deriv A w S x0 x).gradient

lemma loss_smooth (x y : Space d) :
    ‖gradient (loss A w S x0) x - gradient (loss A w S x0) y‖ ≤
      1024 * S.a / S.lam ^ 2 * ‖x-y‖ := by
  let R := rotation A w
  have h := objGrad_lipschitz S A.anchor (R.symm x0) (R.symm x) (R.symm y)
  rw [← R.norm_map (_ - _), map_sub, ← map_sub R.symm, LinearIsometryEquiv.norm_map] at h
  simp only [loss_grad, force, toUnit, map_smul, map_sub]
  simpa only [R, objGrad, toUnit, map_smul, map_sub] using h

lemma loss_gap (x : Space d) : loss A w S x0 x0 - loss A w S x0 x ≤ 3 * S.a * (n+1 : ℝ) := by
  unfold loss objective
  rw [show toUnit S ((rotation A w).symm x0) ((rotation A w).symm x0) = 0 by simp [toUnit],
    hardValue_zero]
  have h := mul_le_mul_of_nonneg_left (hardValue_lower A.anchor
    (toUnit S ((rotation A w).symm x0) ((rotation A w).symm x))) S.ha.le
  linarith [S.ha]

variable (c : Fin D) (s H : ℕ) [NeZero H] [NeZero M]

omit [NeZero M] in
lemma mask_measurable (z : Fin s → Fin M) : Measurable (fun x => masked A w c x z) := by
  have hm (v : Word (n+1) M D) : Continuous (force A v) :=
    (rotation A v).continuous.comp ((hardGrad_continuous A.anchor).comp (rotation A v).symm.continuous)
  have hb (i : Fin (n+1)) : MeasurableSet {x | blocked A w c x z i} := by
    have hp : Continuous (fun x => project A (eraseSlots w z c) x i) := by
      unfold project
      fun_prop
    apply MeasurableSet.inter (measurableSet_lt measurable_const hp.abs.measurable)
    change MeasurableSet {x | ∀ j, |slots A w x i (z j)| ≤ cutoff M}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by unfold slots; fun_prop) measurable_const
  apply Measurable.ite _ measurable_const (hm _).measurable
  apply MeasurableSet.inter (measurableSet_le measurable_norm measurable_const)
  change MeasurableSet {x | ∃ i, blocked A w c x z i}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion hb

abbrev Draw (M s H : ℕ) := (Fin s → Fin M) × Fin H

noncomputable def answer (x : Space d) (z : Draw M s H) :=
  correct ((S.a/S.lam) • force A w (toUnit S x0 x))
    ((S.a/S.lam) • masked A w c (toUnit S x0 x) z.1) z.2

noncomputable def provider (r : unitInterval) : Oracle (Space d) (Space d) where
  Seed := fun _ => Draw M s H
  law := stream (Fin s → Fin M) H r
  answer := fun _ (_,x) z => answer A w S x0 c s H x z

structure Design (p : Params) (n M D s H N : ℕ) (S : Scale) (r : unitInterval) (δ : ℝ) : Prop where
  eps : 0 < p.ε
  relax : (r : ℝ) = 1/p.τ
  ratio : S.a/S.lam = 60*p.ε
  smooth : 1024 * S.a / S.lam ^ 2 = p.L
  gap : 3 * S.a * (n+1 : ℝ) ≤ p.Δ
  pos : 0 < M
  samples : 0 < s
  gate : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16
  error : (n+1 : ℕ) * (4 * ((Real.sqrt M)⁻¹ * (s * 2)) *
        (32 * (n+1 : ℝ) + 1024 * (2 * radius n))) ≤ δ
  risk : (n+1 : ℕ) * (256 * (2 * radius n)^2) *
        (32 * (n+1 : ℝ))^2 ≤ (s : ℝ) * δ^2
  noise : (H : ℝ)^2 * (S.a/S.lam)^2 * (2*δ^2) ≤ p.σ^2
  time : N * ((r : ℝ) + n * (H : ℝ)⁻¹) ≤ (n : ℝ) / 4
  length : 0 < n
  room : 8 * ((N+1 : ℕ) * (((n+1 : ℕ) : ℝ)*M * (2*radius n)^2)) ≤ (D : ℝ)*(cutoff M)^2

variable {p : Params} {N : ℕ} {r : unitInterval} {δ : ℝ}

lemma admissible (B : Layout p.d (n+1) M D) (h : Design p n M D s H N S r δ) :
    spec.admissible p (loss B w S p.x0) (provider B w S p.x0 c s H r) := by
  let Z := Draw M s H
  let π := uniform Z
  refine ⟨?_, ?_, ?_, Z, inferInstance, refreshKernel π r, inferInstance, π,
    answer B w S p.x0 c s H, rfl, refreshKernel_stationary _ _, ?_, ?_,
    fun x => MarkovProduct.finite_integrable _ _, ?_,
    fun x => MarkovProduct.finite_integrable _ _, ?_⟩
  · intro x
    rw [loss_grad]
    exact loss_deriv B w S p.x0 x
  · intro x y
    rw [← h.smooth]
    exact loss_smooth B w S p.x0 x y
  · intro x
    exact (loss_gap B w S p.x0 x).trans h.gap
  · intro t z
    apply (MarkovParityChain.refresh_mixing π r t z).trans
    rw [h.relax, show -(1/p.τ)*(t : ℝ) = -(t : ℝ)/p.τ by ring]
    linarith [Real.exp_pos (-(t : ℝ)/p.τ)]
  · apply measurable_from_prod_countable_left
    intro z
    have hf : Continuous (force B w) :=
      (rotation B w).continuous.comp ((hardGrad_continuous B.anchor).comp (rotation B w).symm.continuous)
    have hx := (toUnit_continuous S p.x0).measurable
    have hy := (mask_measurable B w c s z.1).comp hx
    have hg := hf.measurable.comp hx
    have hs := hy.const_smul (S.a/S.lam)
    exact hs.add (((hg.const_smul (S.a/S.lam)).sub hs).const_smul
      (if z.2 = 0 then (H : ℝ) else 0))
  · intro x
    rw [loss_grad]
    exact correct_mean _ (fun z => (S.a/S.lam) • masked B w c (toUnit S p.x0 x) z)
  · intro x
    rw [loss_grad]
    apply correct_variance (H := H) _ (fun z => (S.a/S.lam) • masked B w c (toUnit S p.x0 x) z)
    simp only [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    have hm := mask_risk B w h.pos c (toUnit S p.x0 x) h.gate δ h.error h.samples h.risk
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (sq_nonneg _)).trans
    linarith [mul_le_mul_of_nonneg_left h.noise
      (Nat.cast_nonneg (Fintype.card (Fin s → Fin M)))]

end LongTails.Proofs.MarkovOmission
