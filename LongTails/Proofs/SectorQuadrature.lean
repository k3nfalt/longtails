module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FunProp

public section

open Set Metric

namespace LongTails.Proofs.SectorQuadrature

noncomputable section

variable {n : ℕ}

private def weights (m : ℕ) : Set (Fin m → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma compact_weights (m : ℕ) : IsCompact (weights m) := by
  refine isCompact_Icc.of_isClosed_subset (s := Icc (0 : Fin m → ℝ) 1) ?_ ?_
  · change IsClosed ({w : Fin m → ℝ | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1})
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    refine ⟨hw.1, fun i => ?_⟩
    exact (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
      (Finset.mem_univ i)).trans hw.2.le

private lemma compact_hull (s : Set (Fin n → ℝ)) (hs : IsCompact s) (hne : s.Nonempty) :
    IsCompact (convexHull ℝ s) := by
  classical
  let m := n + 1
  let C := (weights m) ×ˢ (Set.univ.pi fun _ : Fin m => s)
  let g := fun a : (Fin m → ℝ) × (Fin m → Fin n → ℝ) => ∑ i, a.1 i • a.2 i
  have hc : IsCompact C := (compact_weights m).prod (isCompact_univ_pi fun _ => hs)
  have heq : convexHull ℝ s = g '' C := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hi, z, w, hz, ha, hp, hw, hsum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
        simpa [m, Module.finrank_pi] using ha.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      obtain ⟨y, hy⟩ := hne
      let v := Function.extend e w (fun _ => 0)
      let b := Function.extend e z (fun _ => y)
      have hv : ∀ i, v (e i) = w i := fun i => e.injective.extend_apply _ _ _
      have hb : ∀ i, b (e i) = z i := fun i => e.injective.extend_apply _ _ _
      have hv0 : ∀ j, j ∉ Set.range e → v j = 0 := by
        intro j hj
        simp [v, show ¬ ∃ i, e i = j from hj]
      refine ⟨(v, b), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        change 0 ≤ v j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hv]
          exact (hp i).le
        · exact (hv0 j hj).ge
      · change ∑ j, v j = 1
        rw [← hw]
        exact (Fintype.sum_of_injective e e.injective w v hv0 (fun i => (hv i).symm)).symm
      · intro j _
        change b j ∈ s
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hb]
          exact hz ⟨i, rfl⟩
        · simpa [b, Function.extend, show ¬ ∃ i, e i = j from hj] using hy
      · change ∑ j, v j • b j = x
        rw [← hsum]
        exact (Fintype.sum_of_injective e e.injective (fun i => w i • z i) (fun j => v j • b j)
          (fun j hj => by rw [hv0 j hj, zero_smul])
          (fun i => by rw [hv, hb])).symm
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hz i (mem_univ i)))
  rw [heq]
  exact hc.image (by unfold g; fun_prop)

lemma quadrature (f : Fin n → ℂ → ℂ) (hf : ∀ i, DiffContOnCl ℂ (f i) (ball 0 1))
    (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℂ) (w : ι → ℝ),
      Fintype.card ι ≤ n + 1 ∧ (∀ i, ‖z i‖ = 1) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∀ j, ∑ i, w i * (f j (z i)).re = (f j r).re := by
  classical
  let V := fun x : ℂ => fun j => (f j x).re
  let s := V '' sphere (0 : ℂ) 1
  have hc : IsCompact s := by
    apply (isCompact_sphere _ _).image_of_continuousOn
    exact continuousOn_pi.mpr fun i =>
      Complex.continuous_re.comp_continuousOn ((hf i).continuousOn_ball.mono
        sphere_subset_closedBall)
  have hn : s.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hm : V r ∈ convexHull ℝ s := by
    by_contra h
    obtain ⟨l, u, hu, hl⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ s) (compact_hull s hc hn).isClosed h
    let a := fun i => l (Pi.single i 1)
    let g := fun x => ∑ i, (a i : ℂ) * f i x
    have hg : ∀ x, (g x).re = l (V x) := by
      intro x
      conv_rhs => rw [pi_eq_sum_univ' (V x), map_sum]
      simp [g, Complex.re_sum, a, V, mul_comm]
    have hd : DiffContOnCl ℂ (fun x => Complex.exp (g x)) (ball 0 1) := by
      constructor
      · exact (DifferentiableOn.fun_sum fun i _ =>
          (hf i).differentiableOn.const_mul (a i : ℂ)).cexp
      · exact (continuousOn_finsetSum _ fun i _ =>
          continuousOn_const.mul (hf i).continuousOn).cexp
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd (C := Real.exp u)
      (fun z hz => by
        rw [frontier_ball _ (by norm_num : (1 : ℝ) ≠ 0)] at hz
        rw [Complex.norm_exp, hg, Real.exp_le_exp]
        exact (hu _ (subset_convexHull ℝ s ⟨z, hz, rfl⟩)).le)
      (z := r) (subset_closure (by simpa using hr))
    rw [Complex.norm_exp, hg, Real.exp_le_exp] at hmax
    exact hl.not_ge hmax
  obtain ⟨ι, hi, y, w, hy, ha, hp, hw, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hm
  choose z hz he using fun i => show ∃ z ∈ sphere (0 : ℂ) 1, V z = y i from hy ⟨i, rfl⟩
  refine ⟨ι, hi, z, w, ?_, fun i => by simpa using hz i, hp, hw, fun j => ?_⟩
  · simpa [Module.finrank_pi] using ha.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · simp_rw [← he] at hsum
    simpa [Finset.sum_apply, V] using congrFun hsum j

private lemma fractional (p : ℝ) (hp : 0 < p) :
    DiffContOnCl ℂ (fun z : ℂ => (1 - z) ^ (p : ℂ)) (ball 0 1) := by
  apply DiffContOnCl.mk_ball
  · apply ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
    intro z hz
    left
    change 0 < (1 - z).re
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm z).trans_lt (by simpa using hz))
  · intro z hz
    have hz' : 0 ≤ (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      exact sub_nonneg.mpr ((Complex.re_le_norm z).trans (by simpa using hz))
    exact ((Complex.continuousAt_cpow_const_of_re_pos (.inl hz')
      (show 0 < (p : ℂ).re from hp)).comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt

lemma moments (T : ℕ) {p r μ c : ℝ} (hp : 0 < p) (hr : 0 < r) (hr1 : r < 1)
    (hzero : μ * r = c * (1 - r) ^ p) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℂ) (w : ι → ℝ),
      Fintype.card ι ≤ T + 2 ∧ (∀ i, ‖z i‖ = 1) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∀ j : ℕ, j ≤ T →
        ∑ i, w i * (z i ^ T * ((μ : ℂ) - c * (1 - z i) ^ (p : ℂ) / z i) ^ j).re =
          if j = 0 then r ^ T else 0 := by
  let g := fun z : ℂ => μ * z - c * (1 - z) ^ (p : ℂ)
  let f := fun j : Fin (T + 1) => fun z : ℂ => z ^ (T - j.val) * g z ^ j.val
  have hg : DiffContOnCl ℂ g (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · exact ((differentiableOn_const _).mul differentiableOn_id).sub
        ((differentiableOn_const _).mul (fractional p hp).1)
    · exact (continuousOn_const.mul continuousOn_id).sub
        (continuousOn_const.mul (fractional p hp).2)
  have hf : ∀ j, DiffContOnCl ℂ (f j) (ball 0 1) := fun j =>
    ⟨(differentiableOn_id.pow _).mul (hg.1.pow _),
      (continuousOn_id.pow _).mul (hg.2.pow _)⟩
  have hr' : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos hr] using hr1
  obtain ⟨ι, hi, z, w, hn, hz, hw, hs, he⟩ := quadrature f hf r hr'
  refine ⟨ι, hi, z, w, hn, hz, hw, hs, fun j hj => ?_⟩
  have hg0 : g r = 0 := by
    have h := congrArg Complex.ofReal hzero
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow (sub_nonneg.mpr hr1.le),
      Complex.ofReal_sub, Complex.ofReal_one] at h
    exact sub_eq_zero.mpr h
  let k : Fin (T + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have heq : ∀ i, f k (z i) =
      z i ^ T * ((μ : ℂ) - c * (1 - z i) ^ (p : ℂ) / z i) ^ j := by
    intro i
    have hzi : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have h : g (z i) = z i * ((μ : ℂ) - c * (1 - z i) ^ (p : ℂ) / z i) := by
      unfold g
      rw [mul_sub, mul_div_cancel₀ _ hzi, mul_comm (z i)]
    dsimp only [f, k]
    rw [h, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  simp_rw [← heq]
  rw [he k]
  by_cases hj0 : j = 0
  · simp [f, k, hj0, ← Complex.ofReal_pow]
  · simp [f, k, hg0, hj0, zero_pow hj0]

end

end LongTails.Proofs.SectorQuadrature
