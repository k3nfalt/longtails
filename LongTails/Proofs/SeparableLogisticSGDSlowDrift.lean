import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDSlowDrift

lemma exp_le_one_add_e_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + Real.exp 1 * x := by
  have hconv := (convexOn_exp).2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.2 hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have h : Real.exp x ≤ (1 - x) + x * Real.exp 1 := by
    simpa [show (1 - x) * 0 + x * 1 = x by ring] using hconv
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

lemma mul_exp_div_le {a u : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u) :
    u * Real.exp (a / (1 + u)) ≤ u + Real.exp 1 * a := by
  have h1u : 0 < 1 + u := by linarith
  have hx0 : 0 ≤ a / (1 + u) := div_nonneg ha0 h1u.le
  have hx1 : a / (1 + u) ≤ 1 := by
    rw [div_le_one h1u]; linarith
  have hexp := exp_le_one_add_e_mul hx0 hx1
  have hfrac : u * (a / (1 + u)) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ h1u]; nlinarith
  calc u * Real.exp (a / (1 + u)) ≤ u * (1 + Real.exp 1 * (a / (1 + u))) :=
        mul_le_mul_of_nonneg_left hexp hu
    _ = u + Real.exp 1 * (u * (a / (1 + u))) := by ring
    _ ≤ u + Real.exp 1 * a := by
        have := Real.exp_pos 1
        nlinarith

lemma exp_drift_bound {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hstep : ∀ t, x (t + 1) ≤ x t + a * Real.sigmoid (-x t)) (t : ℕ) :
    Real.exp (x t) ≤ 1 + Real.exp 1 * a * t := by
  induction t with
  | zero => simp [hx0]
  | succ t ih =>
    have hs : Real.sigmoid (-x t) = 1 / (1 + Real.exp (x t)) := by
      rw [Real.sigmoid_def, neg_neg, one_div]
    have hu := Real.exp_pos (x t)
    have h1 : Real.exp (x (t + 1)) ≤ Real.exp (x t) * Real.exp (a / (1 + Real.exp (x t))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := hstep t
      rw [hs] at this
      linarith [show a * (1 / (1 + Real.exp (x t))) = a / (1 + Real.exp (x t)) by ring]
    have h2 := mul_exp_div_le ha0 ha1 hu.le
    push_cast
    nlinarith [Real.exp_pos 1]

section Vector

variable {d : ℕ} {ι : Type*} (i0 i1 : Fin d) (γ η : ℝ) (z : ι → EuclideanSpace ℝ (Fin d))
  (idx : ℕ → ι)

noncomputable def iterate : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => iterate t + (η * Real.sigmoid (-⟪iterate t, z (idx t)⟫)) • z (idx t)

variable {i0 i1 γ η z}

lemma inner_eq_two (hne : i0 ≠ i1) (hz : ∀ k j, j ≠ i0 → j ≠ i1 → z k j = 0)
    (w : EuclideanSpace ℝ (Fin d)) (k : ι) :
    ⟪w, z k⟫ = w i0 * z k i0 + w i1 * z k i1 := by
  rw [PiLp.inner_apply, Fintype.sum_eq_add i0 i1 hne]
  · simp [mul_comm]
  · intro j hj
    simp [hz k j hj.1 hj.2]

lemma iterate_coord_nonneg (hη : 0 ≤ η) (hz1 : ∀ k, 0 ≤ z k i1) (t : ℕ) :
    0 ≤ iterate η z idx t i1 := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    simp only [iterate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := Real.sigmoid_pos (-⟪iterate η z idx t, z (idx t)⟫)
    have := hz1 (idx t)
    positivity

lemma iterate_drift (hne : i0 ≠ i1) (hz : ∀ k j, j ≠ i0 → j ≠ i1 → z k j = 0)
    (hγ : 0 < γ) (hη : 0 ≤ η) (hz0 : ∀ k, z k i0 = γ) (hz1 : ∀ k, 0 ≤ z k i1) (t : ℕ) :
    γ * iterate η z idx (t + 1) i0 ≤
      γ * iterate η z idx t i0 + η * γ ^ 2 * Real.sigmoid (-(γ * iterate η z idx t i0)) := by
  set w := iterate η z idx t
  have hstep : iterate η z idx (t + 1) i0 =
      w i0 + η * Real.sigmoid (-⟪w, z (idx t)⟫) * γ := by
    simp [iterate, w, hz0]
  have hm : γ * w i0 ≤ ⟪w, z (idx t)⟫ := by
    rw [inner_eq_two hne hz, hz0]
    have := iterate_coord_nonneg idx hη hz1 t
    have := hz1 (idx t)
    nlinarith
  have hmono : Real.sigmoid (-⟪w, z (idx t)⟫) ≤ Real.sigmoid (-(γ * w i0)) :=
    Real.sigmoid_le (by linarith)
  rw [hstep]
  have hγ2 : 0 ≤ η * γ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmono hγ2]

lemma exp_iterate_le (hne : i0 ≠ i1) (hz : ∀ k j, j ≠ i0 → j ≠ i1 → z k j = 0)
    (hγ : 0 < γ) (hη : 0 ≤ η) (hηγ : η * γ ^ 2 ≤ 1) (hz0 : ∀ k, z k i0 = γ)
    (hz1 : ∀ k, 0 ≤ z k i1) (t : ℕ) :
    Real.exp (γ * iterate η z idx t i0) ≤ 1 + Real.exp 1 * (η * γ ^ 2) * t :=
  exp_drift_bound (by positivity) hηγ (fun t => γ * iterate η z idx t i0)
    (by simp [iterate]) (fun t => iterate_drift idx hne hz hγ hη hz0 hz1 t) t

lemma iterate_coord0_nonneg (hγ : 0 < γ) (hη : 0 ≤ η) (hz0 : ∀ k, z k i0 = γ) (t : ℕ) :
    0 ≤ iterate η z idx t i0 := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    simp only [iterate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0]
    have := Real.sigmoid_pos (-⟪iterate η z idx t, z (idx t)⟫)
    positivity

end Vector

lemma log_one_add_inv_exp_ge {x : ℝ} (hx : 0 ≤ x) :
    1 / (2 * Real.exp x) ≤ Real.log (1 + Real.exp (-x)) := by
  have hu := Real.exp_pos x
  have hu1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hy : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
  have hpos : 0 < 1 + Real.exp (-x) := by positivity
  have key : 1 - 1 / (1 + Real.exp (-x)) ≤ Real.log (1 + Real.exp (-x)) := by
    simpa [one_div] using Real.one_sub_inv_le_log_of_pos hpos
  have h2 : 1 / (2 * Real.exp x) ≤ 1 - 1 / (1 + Real.exp (-x)) := by
    rw [hy]
    field_simp
    nlinarith
  linarith


lemma iterate_log_loss_ge {d : ℕ} {ι : Type*} {i0 i1 : Fin d} {γ η : ℝ}
    {z : ι → EuclideanSpace ℝ (Fin d)} (idx : ℕ → ι) (hne : i0 ≠ i1)
    (hz : ∀ k j, j ≠ i0 → j ≠ i1 → z k j = 0) (hγ : 0 < γ) (hη : 0 ≤ η) (hηγ : η * γ ^ 2 ≤ 1)
    (hz0 : ∀ k, z k i0 = γ) (hz1 : ∀ k, 0 ≤ z k i1) (t : ℕ) :
    1 / (2 * (1 + Real.exp 1 * (η * γ ^ 2) * t)) ≤
      Real.log (1 + Real.exp (-(γ * iterate η z idx t i0))) := by
  have hx : 0 ≤ γ * iterate η z idx t i0 :=
    mul_nonneg hγ.le (iterate_coord0_nonneg idx hγ hη hz0 t)
  have h1 := log_one_add_inv_exp_ge hx
  have h2 := exp_iterate_le idx hne hz hγ hη hηγ hz0 hz1 t
  have hpos := Real.exp_pos (γ * iterate η z idx t i0)
  calc 1 / (2 * (1 + Real.exp 1 * (η * γ ^ 2) * t))
      ≤ 1 / (2 * Real.exp (γ * iterate η z idx t i0)) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
    _ ≤ _ := h1

end LongTails.Proofs.SeparableLogisticSGDSlowDrift
