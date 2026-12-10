import LongTails.Proofs.StrongGrowthSplitGeometry
import LongTails.Proofs.StrongGrowthSplitWeights

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

lemma ratio_bounds (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0)
    (hQ : 1 ≤ confidence p) {A : ℝ} (hA : 0 < A) :
    0 < ratio p A ∧ ratio p A ≤ 1 ∧
    8192 * confidence p * A * ratio p A ^ 2 * p.L0 ≤ 1 ∧
    slope p * p.R * ratio p A ≤ scale p := by
  let J := scale p
  let U := Real.sqrt (confidence p * p.L0 * A)
  have hJ : 1 ≤ J := scale_ge_one p hR
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hQ0 : 0 < confidence p := by linarith
  have hu : U^2 = confidence p * p.L0 * A := Real.sq_sqrt (by positivity)
  have hs := slope_pos p hR
  have hj : J^2 = 1+slope p*p.R := Real.sq_sqrt (by positivity)
  have hd : 0 < 4*J+128*U := by linarith
  have hr : 0 < ratio p A := one_div_pos.mpr hd
  have he : ratio p A * (4*J+128*U) = 1 := one_div_mul_cancel hd.ne'
  have hsmall : 128*(ratio p A*U) ≤ 1 := by nlinarith [mul_nonneg hr.le (show 0 ≤ J by linarith)]
  refine ⟨hr, (div_le_one hd).mpr (by linarith), ?_, ?_⟩
  · have h2 := pow_le_pow_left₀ (by positivity) hsmall 2
    nlinarith only [h2, congrArg (fun w : ℝ => (ratio p A)^2*w) hu,
      sq_nonneg (ratio p A * U)]
  · have hh : ratio p A * J ≤ 1 := by nlinarith [mul_nonneg hr.le hU, mul_nonneg hr.le (by linarith : 0 ≤ J)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ J by linarith),
      congrArg (fun w : ℝ => ratio p A*w) hj, hr]

lemma increment_bounds (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0)
    (hQ : 1 ≤ confidence p) {A : ℝ} (hA : 0 < A) (v : Space p) :
    let r := ratio p A
    let a := increment p A v
    0 < a ∧ a ≤ A*r ∧
    8192 * confidence p * a * r * (p.L0 + 2*slope p*‖v‖) ≤ 1 ∧
    8192 * confidence p * a * ‖v‖ ≤ p.R ∧
    (A*r/4 ≤ a ∨ p.R ≤ 49152 * confidence p * scale p * a * ‖v‖) := by
  let r := ratio p A
  let a := increment p A v
  let Q := confidence p
  let S := slope p
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hs : 0 < S := slope_pos p hR
  obtain ⟨hr, _, hb, hscale⟩ := ratio_bounds p hR h0 hQ hA
  change 0 < r at hr
  let L := p.L0+2*S*‖v‖
  have hL : 0 < L := by dsimp [L]; positivity
  let D := 1+8192*Q*A*r*(r*L+‖v‖/p.R)
  have hD : 1 ≤ D := by dsimp [D]; exact le_add_of_nonneg_right (by positivity)
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have ha : 0 < a := div_pos (mul_pos hA hr) hD0
  have he : a*D = A*r := div_mul_cancel₀ _ hD0.ne'
  have h1 : a ≤ A*r := by nlinarith [mul_le_mul_of_nonneg_left hD ha.le]
  have h2 : 8192*Q*a*(r*L+‖v‖/p.R) ≤ 1 := by
    apply le_of_mul_le_mul_left (a := A*r) _ (mul_pos hA hr)
    dsimp [D] at he
    nlinarith only [he, ha]
  have h3 := mul_le_mul_of_nonneg_left (show r*L ≤ r*L+‖v‖/p.R from le_add_of_nonneg_right (by positivity))
    (show 0 ≤ 8192*Q*a by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 hR.le
  have heq : ‖v‖/p.R*p.R = ‖v‖ := div_mul_cancel₀ _ hR.ne'
  refine ⟨ha,h1,?_,?_,?_⟩
  · change 8192*Q*a*r*L ≤ 1
    linarith only [h2,h3]
  · change 8192*Q*a*‖v‖ ≤ p.R
    nlinarith only [h4, congrArg (fun z : ℝ => 8192*Q*a*z) heq,
      mul_nonneg (mul_nonneg (show 0 ≤ 8192*Q*a*r by positivity) hL.le) hR.le]
  · exact LongTails.Proofs.StrongGrowthSplitWeights.weight_dichotomy hA hr hq h0.le hs.le
      (norm_nonneg _) hR (scale_ge_one p hR) hb hscale he

end OracleTemplate.StrongGrowthSplit
