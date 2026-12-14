import LongTails.Proofs.SeparableLogisticExecution
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticComparator

lemma loss_le_twice_weight {s : ℝ} (h : Real.sigmoid (-s) < 1/2) :
    Real.log (1 + Real.exp (-s)) ≤ 2 * Real.sigmoid (-s) := by
  have hc : 1 ≤ 2 * Real.sigmoid s := by rw [Real.sigmoid_neg] at h; linarith
  rw [← Real.sigmoid_mul_rexp_neg s, ← mul_assoc]
  calc
    _ ≤ Real.exp (-s) := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-s) by positivity)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hc

lemma softplus_tangent (s t : ℝ) :
    Real.log (1 + Real.exp (-s)) + (s - t) * Real.sigmoid (-s) ≤
      Real.log (1 + Real.exp (-t)) := by
  let q := Real.sigmoid (-s)
  have hq : 0 ≤ q := Real.sigmoid_nonneg _
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr (Real.sigmoid_le_one _)
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (s - t))
    hq' hq (by ring : 1 - q + q = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have hfrac : q * (1 + Real.exp (-s)) = Real.exp (-s) := by
    dsimp [q, Real.sigmoid]
    rw [neg_neg, Real.exp_neg]
    field_simp; ring
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity)]
  rw [mul_comm (s - t), ← show q = Real.sigmoid (-s) from rfl]
  calc
    (1 + Real.exp (-s)) * Real.exp (q * (s - t)) ≤
      (1 + Real.exp (-s)) * (1 - q + q * Real.exp (s - t)) := by gcongr
    _ = 1 + Real.exp (-t) := by
      have he : Real.exp (-s) * Real.exp (s - t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination -hfrac + Real.exp (s - t) * hfrac + he

lemma norm_signed_le {p : Params} (D : Data p) (i : Fin p.n) :
    ‖signed D i‖ ≤ radius D := by
  have h : ‖D.x i‖ ≤ radius D := le_ciSup (Finite.bddAbove_range (fun j => ‖D.x j‖)) i
  unfold signed
  split <;> simpa using h


lemma exists_separator {p : Params} (D : Instance p) (hγ : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ / 2 ≤ ⟪u, signed D.val i⟫ := by
  let e : Point p := EuclideanSpace.single (0 : Fin p.n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, he⟩⟩
  have hm : p.γ / 2 < margin D.val := by rw [D.property.1]; linarith
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hm
  refine ⟨u.val, u.property, fun i => hu.le.trans ?_⟩
  exact ciInf_le (Finite.bddBelow_range (fun j => ⟪u.val, signed D.val j⟫)) i

noncomputable def mass {p : Params} (D : Data p) (w : Point p) : ℝ :=
  (∑ i, Real.sigmoid (-⟪w, signed D i⟫)) / (p.n : ℝ)

lemma mass_mem {p : Params} (D : Data p) (w : Point p) :
    0 ≤ mass D w ∧ mass D w ≤ 1 := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _) hn.le
  · rw [mass, div_le_iff₀ hn, one_mul]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin p.n) _ => Real.sigmoid_le_one (-⟪w, signed D i⟫))

lemma gradient_norm_le {p : Params} (D : Data p) (w : Point p) :
    ‖gradient D w‖ ≤ mass D w * radius D := by
  let q := fun i => Real.sigmoid (-⟪w, signed D i⟫)
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  rw [gradient, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (p.n : ℝ)⁻¹ * ∑ i, ‖q i • signed D i‖ := by
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (p.n : ℝ)⁻¹ * ∑ i, q i * radius D := by
      gcongr with i
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_signed_le D i) (Real.sigmoid_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold mass q; ring

lemma gradient_sq_le {p : Params} (D : Data p) (w : Point p) :
    ‖gradient D w‖ ^ 2 ≤ radius D ^ 2 * mass D w := by
  have hnorm := gradient_norm_le D w
  have hr := (norm_nonneg _).trans (norm_signed_le D (0 : Fin p.n))
  obtain ⟨hm, hm'⟩ := mass_mem D w
  calc
    _ ≤ (mass D w * radius D) ^ 2 := by gcongr
    _ ≤ radius D ^ 2 * mass D w := by
      rw [mul_pow, mul_comm (radius D ^ 2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hm (sub_nonneg.mpr hm')]) (sq_nonneg _)


lemma comparison_step {p : Params} (D : Data p) (w z : Point p) {η L : ℝ}
    (hη : 0 < η) (hz : ∀ i, L + η * radius D ^ 2 / 2 ≤ ⟪z, signed D i⟫) :
    ‖SeparableLogisticExecution.step D η w - z‖ ^ 2 +
      2 * η * (loss D w - Real.log (1 + Real.exp (-L))) ≤ ‖w - z‖ ^ 2 := by
  let q := fun i => Real.sigmoid (-⟪w, signed D i⟫)
  have hp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hi (i : Fin p.n) :
      Real.log (1 + Real.exp (-⟪w, signed D i⟫)) - Real.log (1 + Real.exp (-L)) +
        η * radius D ^ 2 / 2 * q i ≤ q i * ⟪z - w, signed D i⟫ := by
    rw [inner_sub_left]
    have h := softplus_tangent ⟪w, signed D i⟫ L
    change _ + _ * q i ≤ _ at h
    nlinarith [mul_le_mul_of_nonneg_left (hz i) (Real.sigmoid_nonneg (-⟪w, signed D i⟫))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hg : loss D w - Real.log (1 + Real.exp (-L)) + η * radius D ^ 2 / 2 * mass D w ≤
      ⟪w - z, gradient D w⟫ := by
    simp only [gradient, inner_neg_right, real_inner_smul_right, inner_sum, inner_sub_left,
      loss, mass, div_eq_inv_mul]
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib] at hs
    dsimp only [q] at hs
    field_simp [hp.ne']
    simp only [mul_comm] at hs ⊢
    linarith only [hs]
  have hsq := gradient_sq_le D w
  unfold SeparableLogisticExecution.step
  rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * η),
    mul_le_mul_of_nonneg_left hsq (sq_nonneg η)]


lemma reaches_of_comparison {p : Params} (D : Data p) (z : Point p) {η L : ℝ}
    (hη : 0 < η) (hz : ∀ i, L + η * radius D ^ 2 / 2 ≤ ⟪z, signed D i⟫)
    (hL : Real.log (1 + Real.exp (-L)) ≤ p.ε / 2) {K : ℕ} (hk : 0 < K)
    (hK : ‖z‖ ^ 2 ≤ (K : ℝ) * (η * p.ε)) :
    ∃ j < K, loss D ((SeparableLogisticExecution.step D η)^[j] 0) ≤ p.ε := by
  by_contra! hn
  let w := fun j => (SeparableLogisticExecution.step D η)^[j] (0 : Point p)
  have hd (j : ℕ) (hj : j < K) : ‖w (j + 1) - z‖ ^ 2 + η * p.ε < ‖w j - z‖ ^ 2 := by
    have hlt : p.ε < loss D (w j) := hn j hj
    have h := comparison_step D (w j) z hη hz
    simp only [w, Function.iterate_succ_apply']
    change ‖SeparableLogisticExecution.step D η (w j) - z‖ ^ 2 + _ < _
    nlinarith [mul_pos hη (sub_pos.mpr hlt),
      mul_nonneg hη.le (sub_nonneg.mpr hL)]
  have hall (k : ℕ) (hk' : k < K) :
      ‖w (k + 1) - z‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * (η * p.ε) < ‖z‖ ^ 2 := by
    induction k with
    | zero => simpa [w] using hd 0 hk'
    | succ k ih =>
      have hprev := ih (by omega)
      have hnext := hd (k + 1) hk'
      push_cast at hprev ⊢
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := hall k (Nat.lt_succ_self k)
  linarith [sq_nonneg ‖w (k + 1) - z‖]

lemma comparator_horizon {p : Params} (D : Instance p) (hε : 0 < p.ε) (hε' : p.ε < 1)
    (hγ : 0 < p.γ) :
    let L := Real.log (2 / p.ε)
    let η := 2 * L / p.R ^ 2
    let K := ⌈8 * p.R ^ 2 * L / (p.γ ^ 2 * p.ε)⌉₊
    ∃ j < K, loss D.val ((SeparableLogisticExecution.step D.val η)^[j] 0) ≤ p.ε := by
  obtain ⟨u, hu, hi⟩ := exists_separator D hγ
  have hR : 0 < p.R := by
    have h := real_inner_le_norm u (signed D.val (0 : Fin p.n))
    rw [hu, one_mul] at h
    have h' := norm_signed_le D.val (0 : Fin p.n)
    rw [D.property.2] at h'
    linarith [hi 0]
  let L := Real.log (2 / p.ε)
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  let η := 2 * L / p.R ^ 2
  let K := ⌈8 * p.R ^ 2 * L / (p.γ ^ 2 * p.ε)⌉₊
  let z := (4 * L / p.γ) • u
  have hη : 0 < η := by dsimp [η]; positivity
  have hK : 8 * p.R ^ 2 * L / (p.γ ^ 2 * p.ε) ≤ (K : ℝ) := Nat.le_ceil _
  apply reaches_of_comparison D.val z (L := L) hη
  · intro i
    rw [D.property.2, show η * p.R ^ 2 / 2 = L by dsimp [η]; field_simp]
    change _ ≤ ⟪(4 * L / p.γ) • u, signed D.val i⟫
    rw [real_inner_smul_left]
    calc
      L + L = 4 * L / p.γ * (p.γ / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hi i) (by positivity)
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-L) by positivity)
    have he : Real.exp (-L) = p.ε / 2 := by
      rw [Real.exp_neg, Real.exp_log (show 0 < 2 / p.ε by positivity), inv_div]
    linarith
  · exact Nat.ceil_pos.mpr (by positivity)
  · rw [show ‖z‖ = 4 * L / p.γ by
      dsimp [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu, mul_one]]
    calc
      _ = (8 * p.R ^ 2 * L / (p.γ ^ 2 * p.ε)) * (η * p.ε) := by dsimp [η]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

end LongTails.Proofs.SeparableLogisticComparator
