import LongTails.Proofs.PointwiseSaddleEscape

namespace LongTails.Proofs.PointwiseSaddleBudget

open LongTails.Setups.PointwiseSaddle LongTails.Algorithms.PointwiseSaddle
open PointwiseSaddleEscape LongTails.Algorithms

variable {p : Params}

noncomputable def gradientCost (p : Params) : ℝ :=
  p.Δ * Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)

noncomputable def curvatureCost (p : Params) : ℝ := p.Δ * scale p ^ 2 / p.δ

noncomputable def drop (p : Params) : ℝ :=
  min (3 / 4 * PointwiseHessianModelFlow.energyCap (flow p)) (p.δ * radius p ^ 2 / 4)

lemma drop_pos (hp : positive p) : 0 < drop p := by
  have := radius_pos hp
  have := hp.2.2.2.2.2
  exact lt_min (mul_pos (by norm_num) (HessianModelFlowPath.cap_pos (flow_valid hp))) (by positivity)

lemma curvature_pos (hp : positive p) : 0 < curvatureCost p :=
  div_pos (mul_pos hp.2.2.2.1 (pow_pos (scale_pos hp) _)) hp.2.2.2.2.2

lemma gradient_pos (hp : positive p) : 0 < gradientCost p :=
  RelativeHessianTuning.scale_pos (p := ⟨p.d, p.L₀, p.L₁, p.Δ, 0, p.ε⟩)
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, le_rfl, hp.2.2.2.2.1⟩

lemma curvature_identity (hp : positive p) :
    16384 * curvatureCost p * (p.δ * radius p ^ 2 / 4) = p.Δ := by
  have hm := scale_pos hp
  have hd := hp.2.2.2.2.2
  unfold curvatureCost radius
  field_simp
  ring

lemma gradient_identity (hp : positive p) (he : tolerance p = p.ε) :
    32 * gradientCost p * (3 / 4 * PointwiseHessianModelFlow.energyCap (flow p)) = 3 * p.Δ := by
  have hA : 0 < p.L₀ + p.L₁ * p.ε := by
    have h := RelativeHessianTuning.curvature_pos (flow_valid hp)
    change 0 < p.L₀ + p.L₁ * tolerance p at h
    rwa [he] at h
  have hε := hp.2.2.2.2.1
  have ha := Real.sqrt_pos.mpr hA
  have hs := Real.sqrt_pos.mpr hε
  simp only [gradientCost, PointwiseHessianModelFlow.energyCap, PointwiseHessianModelFlow.radius,
    he]
  field_simp
  ring

lemma curvature_limited (hp : positive p) (he : tolerance p = p.δ / scale p) :
    p.δ * radius p ^ 2 / 4 ≤ 3 / 4 * PointwiseHessianModelFlow.energyCap (flow p) := by
  have hm := scale_pos hp
  have hd := hp.2.2.2.2.2
  have ht : 0 < tolerance p := (flow_valid hp).2.2.2.2.2
  have heq : tolerance p * scale p = p.δ := by rw [he, div_mul_cancel₀ _ hm.ne']
  have hroot : Real.sqrt p.L₁ ≤ scale p :=
    le_add_of_nonneg_left (div_nonneg hp.1 hd.le)
  have hL : p.L₀ + p.L₁ * tolerance p ≤ tolerance p * scale p ^ 2 := by
    calc
      _ ≤ p.L₀ + Real.sqrt p.L₁ * scale p * tolerance p := by
        have h := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg p.L₁)
        rw [← pow_two, Real.sq_sqrt hp.2.1] at h
        gcongr
      _ = p.δ * scale p := by
        have hid : p.δ * scale p = p.L₀ + Real.sqrt p.L₁ * p.δ := by
          unfold scale
          field_simp
        rw [hid]
        linear_combination Real.sqrt p.L₁ * heq
      _ = _ := by rw [← heq]; ring
  let r := PointwiseHessianModelFlow.radius (flow p)
  have hR : 0 < r := HessianModelFlowPath.radius_pos (flow_valid hp)
  have hscale : (p.L₀ + p.L₁ * tolerance p) * r ^ 2 = tolerance p / 16 :=
    HessianModelFlowPath.radius_scale (flow_valid hp)
  have hlow : 1 / 4 ≤ scale p * r := by
    have hs : 1 / 16 ≤ (scale p * r) ^ 2 := by
      apply le_of_mul_le_mul_left _ ht
      nlinarith only [hscale, mul_le_mul_of_nonneg_right hL (sq_nonneg r)]
    nlinarith [mul_pos hm hR]
  change p.δ * radius p ^ 2 / 4 ≤ 3 / 4 * (tolerance p * r / 2)
  unfold radius
  rw [← heq]
  field_simp
  nlinarith

lemma budget_large (hp : positive p) :
    let T := max (gradientCost p) (curvatureCost p)
    2 * p.Δ + drop p < ((⌊32768 * T⌋₊ + 2 : ℕ) : ℝ) * drop p := by
  intro T
  have hd := drop_pos hp
  have hc := curvature_identity hp
  have hT : p.Δ ≤ 16384 * T * drop p := by
    unfold drop
    rw [mul_min_of_nonneg _ _ (by have : 0 < T := lt_max_of_lt_right (curvature_pos hp); positivity)]
    have hC : p.Δ ≤ 16384 * T * (p.δ * radius p ^ 2 / 4) := by
      rw [← hc]
      have hδ := hp.2.2.2.2.2
      gcongr
      exact le_max_right _ _
    refine le_min ?_ hC
    rcases le_total p.ε (p.δ / scale p) with he | he
    · have hG := gradient_identity hp (min_eq_left he)
      have hcap := HessianModelFlowPath.cap_pos (flow_valid hp)
      have hg := gradient_pos hp
      have hh : 32 * gradientCost p ≤ 16384 * T := by
        have : gradientCost p ≤ T := le_max_left _ _
        linarith
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 3 / 4 *
        PointwiseHessianModelFlow.energyCap (flow p) by positivity), hp.2.2.2.1]
    · have : 0 < T := lt_max_of_lt_right (curvature_pos hp)
      exact hC.trans (mul_le_mul_of_nonneg_left (curvature_limited hp (min_eq_right he))
        (by positivity))
  push_cast
  linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (32768 * T)) hd]

end LongTails.Proofs.PointwiseSaddleBudget
