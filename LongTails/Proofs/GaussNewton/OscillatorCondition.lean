import Mathlib
import LongTails.Proofs.GaussNewton.Experiments

open Finset Real
open scoped BigOperators
namespace GaussNewtonJMLR.Oscillator
noncomputable section

def inverse {n} (w : Fin n → ℝ) : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap (∑ j ∈ range (n+1), (shift w)^j)

theorem inverse_left {n} (w : Fin n → ℝ) (x : V n) : inverse w (x-shift w x) = x := by
  have he := congrArg (fun T : Module.End ℝ (V n) ↦ T x) (geom_sum_mul_neg (shift w) (n+1))
  rw [shift_nilpotent,sub_zero] at he
  exact he

theorem inverse_right {n} (w : Fin n → ℝ) (y : V n) : inverse w y - shift w (inverse w y) = y := by
  have he := congrArg (fun T : Module.End ℝ (V n) ↦ T y) (mul_neg_geom_sum (shift w) (n+1))
  rw [shift_nilpotent,sub_zero] at he
  exact he

def powers (n : ℕ) (a : ℝ) : V n := WithLp.toLp 2 (fun i ↦ a^i.val)

theorem solve_first_column (n : ℕ) :
    inverse (fun _ : Fin n ↦ 4) (EuclideanSpace.single 0 1) = powers n 4 := by
  rw [← inverse_left (fun _ : Fin n ↦ 4) (powers n 4)]
  congr 1
  ext i
  cases i using Fin.cases with
  | zero => simp [powers,PiLp.sub_apply]
  | succ i => simp [powers,PiLp.sub_apply,pow_succ']

theorem inverse_norm_bounds (n : ℕ) :
    (4:ℝ)^n ≤ ‖inverse (fun _ : Fin n ↦ 4)‖ ∧
      ‖inverse (fun _ : Fin n ↦ 4)‖ ≤ (4^(n+1)-1)/3 := by
  constructor
  · have h := (inverse (fun _ : Fin n ↦ 4)).le_opNorm (EuclideanSpace.single 0 1)
    rw [solve_first_column,PiLp.norm_single] at h
    have hi := PiLp.norm_apply_le (powers n 4) (Fin.last n)
    simp [powers] at hi
    simpa using hi.trans h
  · apply ContinuousLinearMap.opNorm_le_bound _ (by have : (1:ℝ) ≤ 4^(n+1) := one_le_pow₀ (by norm_num); linarith)
    intro v
    have h := inverse_bound (w := fun _ : Fin n ↦ 4) (K := 4) (by norm_num)
      (fun _ ↦ by norm_num) (inverse (fun _ : Fin n ↦ 4) v)
    rw [inverse_right,geom_sum_eq (by norm_num : (4:ℝ) ≠ 1)] at h
    norm_num at h ⊢
    exact h

theorem least_singular_bounds (n : ℕ) :
    3/(4^(n+1)-1) ≤ ‖inverse (fun _ : Fin n ↦ 4)‖⁻¹ ∧
      ‖inverse (fun _ : Fin n ↦ 4)‖⁻¹ ≤ ((4:ℝ)^n)⁻¹ := by
  obtain ⟨h1,h2⟩ := inverse_norm_bounds n
  have hp : 0 < ‖inverse (fun _ : Fin n ↦ 4)‖ := lt_of_lt_of_le (by positivity) h1
  constructor
  · have h := inv_anti₀ hp h2
    simpa [inv_div] using h
  · exact inv_anti₀ (by positivity) h1

theorem cheb_root_jac (n : ℕ) :
    fderiv ℝ (residual cheb) (ones n) = jac (fun _ : Fin n ↦ 4) := by
  rw [(residual_deriv cheb_deriv _).fderiv]
  simp [ones]

theorem least_singular_variational (n : ℕ) :
    IsGreatest {c : ℝ | ∀ x, c*‖x‖ ≤ ‖fderiv ℝ (residual cheb) (ones n) x‖}
      ‖inverse (fun _ : Fin n ↦ 4)‖⁻¹ := by
  let w : Fin n → ℝ := fun _ ↦ 4
  have hpos : 0 < ‖inverse w‖ := lt_of_lt_of_le (by positivity) (inverse_norm_bounds n).1
  rw [cheb_root_jac]
  constructor
  · intro x
    have h := (inverse w).le_opNorm (x-shift w x)
    rw [inverse_left] at h
    rw [← div_eq_inv_mul, div_le_iff₀ hpos]
    simpa [w,mul_comm] using h
  · intro c hc
    by_cases hc0 : c ≤ 0
    · exact hc0.trans (inv_nonneg.mpr (norm_nonneg _))
    have hp := lt_of_not_ge hc0
    have hbound : ‖inverse w‖ ≤ c⁻¹ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hp.le)
      intro y
      have h := hc (inverse w y)
      change c*‖inverse w y‖ ≤ ‖inverse w y-shift w (inverse w y)‖ at h
      rw [inverse_right] at h
      rw [← div_eq_inv_mul, le_div_iff₀ hp]
      simpa [mul_comm] using h
    simpa [w] using inv_anti₀ hpos hbound

private theorem scaled_prefix (n : ℕ) (x : V n) (i : Fin (n+1)) :
    (1/4:ℝ)^i.val * x i = ∑ j ∈ Iic i,
      (1/4:ℝ)^j.val * (x-shift (fun _ : Fin n ↦ 4) x) j := by
  induction i using Fin.induction with
  | zero =>
    have h : Iic (0 : Fin (n+1)) = {0} := by ext j; simp
    simp [h, PiLp.sub_apply]
  | succ i ih =>
    have h : Iic i.succ = insert i.succ (Iic i.castSucc) := by
      ext j; simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]; omega
    have h' : i.succ ∉ Iic i.castSucc := by simp
    rw [h,sum_insert h',← ih]
    simp [PiLp.sub_apply,pow_succ]
    ring

private theorem power_norm_ratio (n : ℕ) : ‖powers n 4‖ = 4^n * ‖powers n (1/4)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  rw [← (Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) ↦ (powers n 4 i)^2))]
  apply Finset.sum_congr rfl
  intro i _
  change (4^(n+1-(i.val+1)) : ℝ)^2 = (4^n)^2*((1/4)^i.val)^2
  rw [Nat.succ_sub_succ_eq_sub]
  have hi : i.val ≤ n := by omega
  rw [← mul_pow, one_div, inv_pow, ← div_eq_mul_inv, eq_comm]
  congr 1
  rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hi]

private theorem decaying_norm_sq (n : ℕ) : ‖powers n (1/4)‖^2 ≤ 16/15 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin (n+1), ((1/4 : ℝ)^i.val)^2) ≤ _
  simp_rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (1/4:ℝ)^2 ≠ 1)]
  norm_num
  linarith [show 0 ≤ (1/16:ℝ)^(n+1) by positivity]

private theorem sharp_upper (n : ℕ) :
    ‖inverse (fun _ : Fin n ↦ 4)‖ ≤ (16/15)*4^n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  let x := inverse (fun _ : Fin n ↦ 4) y
  have hAx : x - shift (fun _ : Fin n ↦ 4) x = y := inverse_right _ _
  have hc := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun j : Fin (n+1) ↦ (1/4 : ℝ)^j.val) (fun j ↦ |y j|)
  simp_rw [sq_abs] at hc
  change _ ≤ √(∑ j, (powers n (1/4) j)^2) * √(∑ j, (y j)^2) at hc
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hc
  have hi (i : Fin (n+1)) : |x i| ≤ (4:ℝ)^i.val * (‖powers n (1/4)‖ * ‖y‖) := by
    have he := scaled_prefix n x i
    rw [hAx] at he
    have hh := abs_sum_le_sum_abs (fun j : Fin (n+1) ↦ (1/4:ℝ)^j.val * y j) (Iic i)
    rw [← he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)^i.val)] at hh
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : 0 < (1/4:ℝ))] at hh
    have hsub : ∑ j ∈ Iic i, (1/4:ℝ)^j.val * |y j| ≤ ∑ j, (1/4:ℝ)^j.val * |y j| :=
      sum_le_univ_sum_of_nonneg fun j ↦ by positivity
    have ht := hh.trans (hsub.trans hc)
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity),mul_comm] at ht
    simpa only [one_div] using ht
  have hn : ‖x‖ ≤ ‖powers n 4‖ * (‖powers n (1/4)‖ * ‖y‖) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
    apply sum_le_sum
    intro i _
    have hh := pow_le_pow_left₀ (abs_nonneg (x i)) (hi i) 2
    simpa [powers,mul_pow] using hh
  change ‖x‖ ≤ _
  rw [power_norm_ratio] at hn
  calc
    _ ≤ _ := hn
    _ = (4:ℝ)^n * ‖powers n (1/4)‖^2 * ‖y‖ := by ring
    _ ≤ _ := by
      grw [decaying_norm_sq n]
      ring_nf
      rfl

private theorem sharp_lower (n : ℕ) :
    (16/15:ℝ) * (4^n-1/16) ≤ ‖inverse (fun _ : Fin n ↦ 4)‖ := by
  let p := powers n 4
  let q := powers n (1/4)
  have hpq : ‖p‖ = 4^n * ‖q‖ := power_norm_ratio n
  have hq0 : q 0 = 1 := by simp [q,powers]
  have hq : 0 < ‖q‖ := by
    apply norm_pos_iff.mpr
    intro h
    simp [h] at hq0
  have he : inverse (fun _ : Fin n ↦ 4) q = (16/15:ℝ) • (p-(1/16:ℝ) • q) := by
    conv_rhs => rw [← inverse_left (fun _ : Fin n ↦ 4) ((16/15:ℝ) • (p-(1/16:ℝ) • q))]
    congr 1
    ext i
    cases i using Fin.cases with
    | zero => norm_num [p,q,powers,PiLp.sub_apply,PiLp.smul_apply]
    | succ i => simp [p,q,powers,PiLp.sub_apply,PiLp.smul_apply,pow_succ]; ring
  have h := (inverse (fun _ : Fin n ↦ 4)).le_opNorm q
  rw [he,norm_smul] at h
  have ht := norm_sub_norm_le p ((1/16:ℝ) • q)
  rw [norm_smul,hpq] at ht
  norm_num at ht h
  apply le_of_mul_le_mul_right (a := ‖q‖) _ hq
  linarith

theorem least_singular_asymptotic :
    Filter.Tendsto (fun n : ℕ ↦ (4:ℝ)^n * ‖inverse (fun _ : Fin n ↦ 4)‖⁻¹)
      Filter.atTop (nhds (15/16)) := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)
  have hlo : Filter.Tendsto (fun n : ℕ ↦ (16/15:ℝ)*(1-(1/16)*(1/4)^n))
      Filter.atTop (nhds (16/15)) := by
    simpa [one_div] using ((hz.const_mul (1/16:ℝ)).const_sub 1).const_mul (16/15:ℝ)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖inverse (fun _ : Fin n ↦ 4)‖ / (4:ℝ)^n)
      Filter.atTop (nhds (16/15)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    · intro n
      rw [le_div_iff₀ (by positivity)]
      change (16/15:ℝ) * (1-(1/16)*(1/4)^n)*4^n ≤ _
      convert sharp_lower n using 1
      rw [div_pow,one_pow]
      field_simp
    · intro n
      exact (div_le_iff₀ (by positivity)).2 (sharp_upper n)
  have h := hlim.inv₀ (by norm_num)
  simpa [inv_div, div_eq_mul_inv] using h

end
end GaussNewtonJMLR.Oscillator
