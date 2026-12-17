import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import LongTails.Proofs.RelativeMonotoneSector

noncomputable section

open Set Module Metric

namespace LongTails.Proofs.RelativeMonotone

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

lemma compact_weights (n : ℕ) : IsCompact (weights n) := by
  have hc : IsClosed (weights n) := by
    unfold weights
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_apply i)).inter (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hc
  intro w hw
  refine ⟨hw.1, fun i => ?_⟩
  exact (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
    (Finset.mem_univ i)).trans_eq hw.2

lemma short_mixture {s : Set E} {x : E} (h : x ∈ convexHull ℝ s) :
    ∃ n ≤ finrank ℝ E + 1, ∃ w : Fin n → ℝ, ∃ z : Fin n → E,
      w ∈ weights n ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι, inst, z, w, hz, ha, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull h
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, ha.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) _), w ∘ e, z ∘ e,
    ⟨fun i => (hw _).le, ?_⟩, fun i => hz ⟨e i, rfl⟩, ?_⟩
  · exact (e.sum_comp w).trans hsum
  · exact (e.sum_comp (fun i => w i • z i)).trans hx

lemma compact_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let f (n : ℕ) (a : (Fin n → ℝ) × (Fin n → E)) := ∑ i, a.1 i • a.2 i
  have he : convexHull ℝ s = ⋃ n ∈ Iic (finrank ℝ E + 1),
      f n '' (weights n ×ˢ Set.pi univ (fun _ => s)) := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_image, mem_prod, Set.mem_pi, mem_univ, true_implies]
    constructor
    · intro hx
      obtain ⟨n, hn, w, z, hw, hz, heq⟩ := short_mixture hx
      exact ⟨n, hn, (w, z), ⟨hw, hz⟩, heq⟩
    · rintro ⟨n, _, ⟨w, z⟩, ⟨hw, hz⟩, heq⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 hz heq
  rw [he]
  exact (finite_Iic _).isCompact_biUnion fun n _ =>
    ((compact_weights n).prod (isCompact_univ_pi fun _ => hs)).image
      (show Continuous (f n) by unfold f; fun_prop)
end

lemma analytic_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : ℂ → E} (hf : DiffContOnCl ℂ f (ball 0 1))
    {r : ℂ} (hr : ‖r‖ < 1) :
    f r ∈ convexHull ℝ (f '' sphere 0 1) := by
  have hs : sphere (0 : ℂ) 1 ⊆ closure (ball 0 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact sphere_subset_closedBall
  by_contra h
  obtain ⟨g, u, hu, ht⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ _) (compact_hull ((isCompact_sphere _ _).image_of_continuousOn
      (hf.continuousOn.mono hs))).isClosed h
  have hd : DiffContOnCl ℂ (fun z => Complex.exp (g (f z))) (ball 0 1) :=
    ⟨(g.differentiable.comp_differentiableOn hf.differentiableOn).cexp,
      (g.continuous.comp_continuousOn hf.continuousOn).cexp⟩
  have hb : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖Complex.exp (g (f z))‖ ≤ Real.exp u := by
    rw [frontier_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hu _ (subset_convexHull ℝ _ ⟨z, hz, rfl⟩)).le
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hb
    (subset_closure (show r ∈ ball (0 : ℂ) 1 by simpa using hr))
  rw [Complex.norm_exp, Real.exp_le_exp] at hle
  exact ht.not_ge hle

def moments (N : ℕ) (p μ : ℝ) (z : ℂ) (i : Fin (N+1)) : ℂ :=
  z ^ (N - i.val) * (μ * z - (1 - z) ^ (p : ℂ)) ^ i.val

lemma moments_regular (N : ℕ) {p : ℝ} (hp : 0 < p) (μ : ℝ) :
    DiffContOnCl ℂ (moments N p μ) (ball 0 1) := by
  constructor
  · intro z hz
    have h : ‖z‖ < 1 := by simpa using hz
    have hs : 1 - z ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm z]
    have hd := ((differentiableAt_const (𝕜 := ℂ) (1 : ℂ)).sub
      (differentiableAt_id (x := z))).cpow_const (c := (p : ℂ)) hs
    apply differentiableWithinAt_pi.mpr
    intro i
    unfold moments
    exact ((differentiableAt_id.pow _).mul (((differentiableAt_const _).mul
      differentiableAt_id).sub hd |>.pow _)).differentiableWithinAt
  · intro z hz
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)] at hz
    have h : ‖z‖ ≤ 1 := by simpa using hz
    have hs : 0 ≤ (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm z]
    have hd : ContinuousAt (fun x : ℂ => (1 - x) ^ (p : ℂ)) z :=
      (Complex.continuousAt_cpow_const_of_re_pos (.inl hs) (by simpa using hp :
        0 < (p : ℂ).re)).comp (continuousAt_const.sub continuousAt_id)
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    exact (continuousAt_id.pow _).mul (((continuousAt_const.mul
      continuousAt_id).sub hd).pow _)

lemma moments_factor (N : ℕ) (p μ : ℝ) {z : ℂ} (hz : z ≠ 0) (i : Fin (N+1)) :
    moments N p μ z i = z ^ N * (μ + symbol p z) ^ i.val := by
  have he : (μ : ℂ) * z - (1 - z) ^ (p : ℂ) = z * (μ + symbol p z) := by
    unfold symbol
    field_simp
    ring
  rw [moments, he, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

structure Quadrature (N : ℕ) (p μ r : ℝ) where
  n : ℕ
  size : n ≤ 2 * N + 3
  w : Fin n → ℝ
  z : Fin n → ℂ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  unit : ∀ i, ‖z i‖ = 1
  identity : ∀ k : ℕ, k ≤ N →
    ∑ i, (w i : ℂ) * z i ^ N * (μ + symbol p (z i)) ^ k =
      if k = 0 then (r : ℂ) ^ N else 0

lemma quadrature_exists (N : ℕ) {p r μ : ℝ} (hp : 0 < p) (hr : 0 < r) (hr' : r < 1)
    (hμ : μ = (1 - r) ^ p / r) : Nonempty (Quadrature N p μ r) := by
  have hrn : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos hr] using hr'
  obtain ⟨n, hn, w, v, hw, hv, he⟩ :=
    short_mixture (analytic_hull (moments_regular N hp μ) hrn)
  choose z hz heq using hv
  have hs : (μ : ℂ) + symbol p r = 0 := by
    rw [hμ, Complex.ofReal_div, Complex.ofReal_cpow (sub_nonneg.mpr hr'.le),
      Complex.ofReal_sub, Complex.ofReal_one, symbol, neg_div, add_neg_cancel]
  refine ⟨⟨n, ?_, w, z, hw.1, hw.2, fun i => by simpa using hz i, ?_⟩⟩
  · rw [Module.finrank_pi_fintype] at hn
    simp [Complex.finrank_real_complex] at hn
    omega
  intro k hk
  let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have h := congrFun he j
  rw [Finset.sum_apply, moments_factor _ _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), hs] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro i _
    have hu : ‖z i‖ = 1 := by simpa using hz i
    rw [← heq i, Pi.smul_apply, moments_factor _ _ _ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),
      Complex.real_smul, mul_assoc]
  · by_cases hk0 : k = 0
    · simp [j, hk0]
    · simp [j, hk0, zero_pow hk0]

end LongTails.Proofs.RelativeMonotone
