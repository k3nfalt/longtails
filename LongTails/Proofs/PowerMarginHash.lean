import LongTails.Proofs.MatrixGeneralizedRademacher
import LongTails.Proofs.PreferenceSignMoments

open Finset
open scoped RealInnerProductSpace BigOperators
open OracleTemplate.MatrixGeneralizedZO

namespace LongTails.Proofs.PowerMarginHash

variable {d m : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma small {x : Space d} {h : ℝ} (hh : 0 < h) (hx : 4*h ≤ ‖x‖) :
    (𝔼 r : Fin d → Bool, if |⟪x,signVec r⟫| ≤ 2*h then (1:ℝ) else 0) ≤ 4/5 := by
  have hq : 0 < ‖x‖ := by linarith
  have he (z : ℝ) :
      (if |z| ≤ 2*h then (1:ℝ) else 0) * (14*‖x‖^4) ≤
        16*‖x‖^4 - 8*‖x‖^2*z^2 + z^4 := by
    rw [show 16*‖x‖^4 - 8*‖x‖^2*z^2 + z^4 = (4*‖x‖^2-z^2)^2 by ring]
    split
    next hz =>
      have ht : z^2 ≤ ‖x‖^2/4 := by nlinarith [sq_abs z,abs_nonneg z]
      have ht' := pow_le_pow_left₀ (by positivity : 0 ≤ 15/4*‖x‖^2)
        (show 15/4*‖x‖^2 ≤ 4*‖x‖^2-z^2 by linarith) 2
      nlinarith only [ht', show 0 ≤ ‖x‖^4 by positivity]
    rw [zero_mul]
    exact sq_nonneg _
  have ht := expect_le_expect (s := univ) (fun r _ => he ⟪x,signVec r⟫)
  rw [← expect_mul,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    ← mul_expect,expect_inner_vec_sq] at ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 14*‖x‖^4)
  linarith only [ht,expect_inner_vec_four x,show 0 ≤ ‖x‖^4 by positivity]

noncomputable def overlap (h : ℝ) (x : Space d) (R : Fin m → Fin d → Bool) :=
  ∏ i, if |⟪x,signVec (R i)⟫| ≤ 2*h then (1:ℝ) else 0

lemma collision {x : Space d} {h : ℝ} (hh : 0 < h) (hx : 4*h ≤ ‖x‖) (m : ℕ) :
    (𝔼 R : Fin m → Fin d → Bool, overlap h x R) ≤ (4/5:ℝ)^m := by
  induction m with
  | zero => simp [overlap]
  | succ m ih =>
    rw [OracleTemplate.NonconvexFiniteSum.expect_function_succ]
    have he (r : Fin d → Bool) (R : Fin m → Fin d → Bool) :
        overlap h x (Fin.cons r R) =
          (if |⟪x,signVec r⟫| ≤ 2*h then (1:ℝ) else 0) * overlap h x R := by
      simp [overlap,Fin.prod_univ_succ]
    simp_rw [he, ← mul_expect]
    rw [← expect_mul,pow_succ']
    exact mul_le_mul (small hh hx) ih
      (expect_nonneg (fun R _ => prod_nonneg (fun i _ => by split <;> norm_num))) (by norm_num)

lemma sixth {x : Space d} (hx : ‖x‖ ≤ 1) :
    (𝔼 r : Fin d → Bool, ⟪x,signVec r⟫ ^ 6) ≤ 72^3 := by
  have hs : ∑ i, x i ^ 2 ≤ 4 := by
    simp_rw [pow_two,← norm_sq_eq_sum]
    nlinarith [norm_nonneg x]
  have he := PreferenceSignMoments.ball_pair_moment (fun i => x i) hs 3 (by decide)
  have hh (r : Fin d → Bool) : ⟪x, signVec r⟫ = RademacherDirections.lin (fun i => x i) r := by
    rw [inner_vec]
    rfl
  simp_rw [hh]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  push_cast
  rw [div_le_iff₀ (by positivity), mul_comm (72^3:ℝ)]
  norm_num at he ⊢
  exact he

noncomputable def risk {n : ℕ} (h : ℝ) (x : Fin n → Space d) (R : Fin m → Fin d → Bool) :=
  ∑ i, ∑ j, if 4*h ≤ ‖x i - x j‖ then overlap h (x i - x j) R else 0

lemma risk_bound {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → Space d) (m : ℕ) :
    (𝔼 R : Fin m → Fin d → Bool, risk h x R) ≤ (n:ℝ)^2 * (4/5:ℝ)^m := by
  have he (i j : Fin n) :
      (𝔼 R : Fin m → Fin d → Bool,
        if 4*h ≤ ‖x i - x j‖ then overlap h (x i - x j) R else 0) ≤ (4/5:ℝ)^m := by
    by_cases ha : 4*h ≤ ‖x i - x j‖
    · simp only [ite_eq_left ha]
      exact collision hh ha m
    simp only [ite_eq_right ha,expect_const_zero]
    positivity
  unfold risk
  simp_rw [expect_sum_comm]
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j)
  simp [pow_two,mul_assoc]

lemma risk_high {n : ℕ} {h : ℝ} (x : Fin n → Space d) (R : Fin m → Fin d → Bool)
    {i j : Fin n} (hx : 4*h ≤ ‖x i - x j‖)
    (hc : ∀ k, |⟪x i, signVec (R k)⟫ - ⟪x j, signVec (R k)⟫| ≤ 2*h) :
    1 ≤ risk h x R := by
  have hn (a b : Fin n) :
      0 ≤ if 4*h ≤ ‖x a - x b‖ then overlap h (x a - x b) R else 0 := by
    split
    · exact prod_nonneg fun _ _ => by split <;> norm_num
    exact le_rfl
  have ht := single_le_sum (s := univ) (fun a _ =>
    sum_nonneg (s := univ) fun b _ => hn a b) (mem_univ i)
  refine le_trans ?_ ((single_le_sum (fun b _ => hn i b) (mem_univ j)).trans ht)
  simp only [ite_eq_left hx,overlap,inner_sub_left,ite_eq_left (hc _),prod_const_one,le_refl]

end LongTails.Proofs.PowerMarginHash
