import LongTails.Setups.HolderSmoothNonconvex
import LongTails.Algorithms.HolderGd
import LongTails.Proofs.Execution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.HolderGd

open LongTails.Algorithms.HolderGd

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma holder_upper (f : E → ℝ) (H ν : ℝ) (hH : 0 ≤ H) (hν : 0 < ν)
    (hg : ∀ y, HasGradientAt f (gradient f y) y)
    (hh : ∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖ ^ ν) (x v : E) :
    f (x + v) ≤ f x + ⟪gradient f x, v⟫ + H * ‖v‖ ^ ν * ‖v‖ := by
  let c : ℝ → E := fun t => x + t • v
  have hc (t : ℝ) : HasDerivAt c v t := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    simpa [c] using h1.const_add x
  have hfc (t : ℝ) : HasDerivAt (fun t => f (c t)) ⟪gradient f (c t), v⟫ t := by
    have h := (hg (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)
    refine h.congr_deriv ?_
    rfl
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t => f (c t))
    (fun t => ⟪gradient f (c t), v⟫) zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hfc t).continuousAt).continuousOn
    (fun t _ => hfc t)
  have e0 : f (c 0) = f x := by simp [c]
  have e1 : f (c 1) = f (x + v) := by simp [c]
  rw [e0, e1, sub_zero, div_one] at hξe
  have h1 : ⟪gradient f (c ξ), v⟫ = ⟪gradient f x, v⟫ + ⟪gradient f (c ξ) - gradient f x, v⟫ := by
    rw [inner_sub_left]; ring
  have h2 : ⟪gradient f (c ξ) - gradient f x, v⟫ ≤ ‖gradient f (c ξ) - gradient f x‖ * ‖v‖ :=
    real_inner_le_norm _ _
  have h3 : ‖gradient f (c ξ) - gradient f x‖ ≤ H * ‖v‖ ^ ν := by
    refine (hh _ _).trans (mul_le_mul_of_nonneg_left ?_ hH)
    have e : c ξ - x = ξ • v := by simp [c]
    rw [e, norm_smul, Real.norm_of_nonneg hξ.1.le]
    refine Real.rpow_le_rpow (mul_nonneg hξ.1.le (norm_nonneg v)) ?_ hν.le
    nlinarith [norm_nonneg v, hξ.2.le]
  nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg v)]

lemma stepSize_pos (H ν ε : ℝ) (hH : 0 < H) (hε : 0 < ε) : 0 < stepSize H ν ε := by
  unfold stepSize
  have : 0 < ε ^ (1 - ν) := Real.rpow_pos_of_pos hε _
  positivity

lemma stepSize_pow (H ν ε : ℝ) (hH : 0 < H) (hν : 0 < ν) (hε : 0 < ε) :
    stepSize H ν ε ^ ν = ε ^ (1 - ν) / (2 * H) := by
  unfold stepSize
  have h0 : 0 ≤ ε ^ (1 - ν) / (2 * H) := by
    have : 0 < ε ^ (1 - ν) := Real.rpow_pos_of_pos hε _
    positivity
  rw [← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hν.ne', Real.rpow_one]

lemma descent (f : E → ℝ) (H ν ε : ℝ) (hH : 0 < H) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : 0 < ε)
    (hg : ∀ y, HasGradientAt f (gradient f y) y)
    (hh : ∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖ ^ ν) (x : E)
    (hx : ε < ‖gradient f x‖) :
    f (x - stepSize H ν ε • gradient f x) ≤ f x - stepSize H ν ε * ε ^ 2 / 2 := by
  set g := gradient f x with hgdef
  set η := stepSize H ν ε with hη
  have hηpos : 0 < η := stepSize_pos H ν ε hH hε
  have hgpos : 0 < ‖g‖ := hε.trans hx
  have h := holder_upper f H ν hH.le hν hg hh x (-(η • g))
  rw [← sub_eq_add_neg] at h
  have e1 : ⟪g, -(η • g)⟫ = -(η * ‖g‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : ‖-(η • g)‖ = η * ‖g‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hηpos.le]
  rw [e1, e2] at h
  have e3 : (η * ‖g‖) ^ ν = ε ^ (1 - ν) / (2 * H) * ‖g‖ ^ ν := by
    rw [Real.mul_rpow hηpos.le hgpos.le, hη, stepSize_pow H ν ε hH hν hε]
  have h4 : ε ^ (1 - ν) ≤ ‖g‖ ^ (1 - ν) :=
    Real.rpow_le_rpow hε.le hx.le (by linarith)
  have h5 : ‖g‖ ^ (1 - ν) * ‖g‖ ^ ν = ‖g‖ := by
    rw [← Real.rpow_add hgpos]; simp
  have hgν : 0 < ‖g‖ ^ ν := Real.rpow_pos_of_pos hgpos _
  have h6 : H * (η * ‖g‖) ^ ν ≤ ‖g‖ / 2 := by
    rw [e3]
    have : H * (ε ^ (1 - ν) / (2 * H) * ‖g‖ ^ ν) = ε ^ (1 - ν) * ‖g‖ ^ ν / 2 := by
      field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right h4 hgν.le
    linarith
  have h7 : H * (η * ‖g‖) ^ ν * (η * ‖g‖) ≤ ‖g‖ / 2 * (η * ‖g‖) :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  have h8 : η * ε ^ 2 ≤ η * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hx.le 2) hηpos.le
  nlinarith

lemma step_frozen (H ν ε : ℝ) (f : E → ℝ) (x : E) (hx : ‖gradient f x‖ ≤ ε) (k : ℕ) :
    (fun y => gdStep H ν ε y (gradient f y))^[k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [gdStep, hx]

lemma iterate_accuracy (f : E → ℝ) (H ν Δ ε : ℝ) (x0 : E)
    (hH : 0 < H) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : 0 < ε)
    (hg : ∀ y, HasGradientAt f (gradient f y) y)
    (hh : ∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖ ^ ν)
    (hΔ : ∀ y, f x0 - f y ≤ Δ) (K : ℕ) (hK : 2 * Δ / (stepSize H ν ε * ε ^ 2) < K) :
    ‖gradient f ((fun y => gdStep H ν ε y (gradient f y))^[K] x0)‖ ≤ ε := by
  set T := fun y => gdStep H ν ε y (gradient f y) with hT
  have hη := stepSize_pos H ν ε hH hε
  by_contra hcon
  push Not at hcon
  have hall : ∀ k ≤ K, ε < ‖gradient f (T^[k] x0)‖ := by
    intro k hk
    by_contra hk'
    push Not at hk'
    have := step_frozen H ν ε f (T^[k] x0) hk' (K - k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at this
    rw [this] at hcon
    linarith
  have hdec : ∀ k ≤ K, f (T^[k] x0) ≤ f x0 - k * (stepSize H ν ε * ε ^ 2 / 2) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hgk := hall k (by omega)
      have ihk := ih (by omega)
      have hstep : T^[k + 1] x0 = T^[k] x0 - stepSize H ν ε • gradient f (T^[k] x0) := by
        rw [Function.iterate_succ_apply']
        change gdStep H ν ε (T^[k] x0) (gradient f (T^[k] x0)) = _
        unfold gdStep
        rw [ite_eq_right (not_le.mpr hgk)]
      rw [hstep]
      have h1 := descent f H ν ε hH hν hν1 hε hg hh (T^[k] x0) hgk
      push_cast
      linarith
  have h1 := hdec K le_rfl
  have h2 := hΔ (T^[K] x0)
  rw [div_lt_iff₀ (by positivity)] at hK
  nlinarith

lemma budget_form (H ν ε : ℝ) (hH : 0 < H) (hν : 0 < ν) (hε : 0 < ε) :
    stepSize H ν ε * ε ^ 2 = ε ^ ((1 + ν) / ν) / (2 * H) ^ (1 / ν) := by
  unfold stepSize
  have h2H : 0 < 2 * H := by positivity
  rw [Real.div_rpow (Real.rpow_pos_of_pos hε _).le h2H.le, ← Real.rpow_mul hε.le,
    div_mul_eq_mul_div]
  congr 1
  rw [← Real.rpow_two, ← Real.rpow_add hε]
  congr 1
  field_simp
  ring

end LongTails.Proofs.HolderGd
