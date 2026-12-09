import LongTails.Proofs.GaussNewton.SecularRoot
import Mathlib.Analysis.SpecificLimits.Basic

namespace GaussNewtonJMLR.Secular
open Set Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {a d : ι → ℝ}

theorem omega_decreasing (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0) :
    StrictAntiOn (moment a d 2) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro x hx
    exact (moment_deriv a d 2 fun i ↦ add_pos_of_nonneg_of_pos (hd i) hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hp i := add_pos_of_nonneg_of_pos (hd i) hx
    rw [(moment_deriv a d 2 hp).deriv]
    have h := moment_pos hp ha 3
    norm_num
    linarith

theorem residual_monotone (hd : ∀ i, 0 ≤ d i) :
    MonotoneOn (fun x ↦ x^2 * moment a d 2 x) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [moment, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx' := add_pos_of_nonneg_of_pos (hd i) hx
  have hy' := add_pos_of_nonneg_of_pos (hd i) hy
  have h : x / (d i + x) ≤ y / (d i + y) := by
    apply (div_le_div_iff₀ hx' hy').mpr
    nlinarith [mul_le_mul_of_nonneg_left hxy (hd i)]
  have h' := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (div_nonneg (le_of_lt hx) hx'.le) (div_nonneg (le_of_lt hy) hy'.le)).mpr h)
    (sq_nonneg (a i))
  rw [div_pow,div_pow] at h'
  convert h' using 1 <;> ring

theorem omega_at_infty (a d : ι → ℝ) : Tendsto (moment a d 2) atTop (𝓝 0) := by
  have h (i : ι) : Tendsto (fun x : ℝ ↦ a i ^ 2 / (d i + x)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_const_nhds.add_atTop tendsto_id))
  unfold moment
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ h i)

theorem omega_consistent_limit (hc : ∀ i, d i = 0 → a i = 0) :
    ContinuousAt (moment a d 2) 0 := by
  apply moment_continuous
  intro i ha
  simpa using fun hd ↦ ha (hc i hd)

theorem omega_inconsistent_limit (hd : ∀ i, 0 ≤ d i) (hp : 0 < perp a d) :
    Tendsto (moment a d 2) (𝓝[>] 0) atTop := by
  have gain : Tendsto (fun t : ℝ ↦ perp a d * (t⁻¹)^2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hp
  apply tendsto_atTop_mono' _ _ gain
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hb := (residual_bracket (a := a) hd ht').1
  rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos ht'),mul_comm]

end
end GaussNewtonJMLR.Secular
