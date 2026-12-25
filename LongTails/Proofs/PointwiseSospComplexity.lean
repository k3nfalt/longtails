import LongTails.Proofs.PointwiseSospEscape

namespace LongTails.Proofs.PointwiseSospComplexity

open LongTails.Setups.PointwiseHessianSosp LongTails.Algorithms.PointwiseHessianSosp
open LongTails.Algorithms.PointwiseHessianModelFlow PointwiseSospEscape

variable {p : Params}

noncomputable def rate (p : Params) : ℝ :=
  max (Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)) (scale p ^ 2 / p.δ ^ 3)

noncomputable def gain (p : Params) : ℝ := 1 / (4000000 * rate p)

lemma rate_pos (hp : regular p) : 0 < rate p :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos (scale_pos hp))
    (pow_pos hp.2.2.2.2.2 _)) (le_max_right _ _)

lemma gain_pos (hp : regular p) : 0 < gain p :=
  div_pos one_pos (mul_pos (by norm_num) (rate_pos hp))

lemma gain_escape (hp : regular p) : gain p ≤ p.δ ^ 3 / (4000000 * scale p ^ 2) := by
  have hd := hp.2.2.2.2.2
  have hb := scale_pos hp
  have hr := rate_pos hp
  have h : scale p ^ 2 / p.δ ^ 3 ≤ rate p := le_max_right _ _
  unfold gain
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [(div_le_iff₀ (pow_pos hd 3)).mp h]

lemma rate_flow (hp : regular p) :
    Real.sqrt (p.L₀ + p.L₁ * tolerance p) / (tolerance p * Real.sqrt (tolerance p)) ≤
      2 * rate p := by
  have hr := rate_pos hp
  have hd := hp.2.2.2.2.2
  have hb := scale_pos hp
  rcases le_total p.ε (p.δ ^ 2 / scale p) with h | h
  · rw [tolerance, min_eq_left h]
    exact (le_max_left _ _).trans (show rate p ≤ 2 * rate p by linarith)
  rw [tolerance, min_eq_right h]
  have hs := Real.sqrt_le_sqrt (tuning hp (le_refl (p.δ ^ 2 / scale p)))
  have ht : Real.sqrt (2 * scale p) ≤ 2 * Real.sqrt (scale p) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  calc
    _ ≤ 2 * Real.sqrt (scale p) /
        (p.δ ^ 2 / scale p * Real.sqrt (p.δ ^ 2 / scale p)) :=
      div_le_div_of_nonneg_right (hs.trans ht) (by positivity)
    _ = 2 * (scale p ^ 2 / p.δ ^ 3) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hd.le]
      have hs' := Real.sqrt_pos.mpr hb
      field_simp
      nlinarith [Real.sq_sqrt hb.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

lemma gain_flow (hp : regular p) : gain p ≤ 3 / 4 * energyCap (flow p) := by
  have he : 0 < tolerance p := (flow_valid hp).2.2.2.2.2
  have hr := rate_pos hp
  have hc := HessianModelFlowPath.cap_pos (flow_valid hp)
  have hA : 0 < p.L₀ + p.L₁ * tolerance p :=
    RelativeHessianTuning.curvature_pos (flow_valid hp)
  have heq : Real.sqrt (p.L₀ + p.L₁ * tolerance p) / (tolerance p * Real.sqrt (tolerance p)) *
      energyCap (flow p) = 1 / 8 := by
    dsimp only [energyCap, LongTails.Algorithms.PointwiseHessianModelFlow.radius, flow]
    have ht := Real.sqrt_pos.mpr he
    have hB := Real.sqrt_pos.mpr hA
    field_simp
    ring
  unfold gain
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (rate_flow hp) hc.le]

lemma large (hp : regular p) :
    2 * p.Δ + gain p < ((⌊8000000 * p.Δ * rate p⌋₊ + 2 : ℕ) : ℝ) * gain p := by
  have hr := rate_pos hp
  have h := Nat.lt_floor_add_one (8000000 * p.Δ * rate p)
  push_cast
  unfold gain
  generalize ⌊8000000 * p.Δ * rate p⌋₊ = N at *
  field_simp
  linarith

end LongTails.Proofs.PointwiseSospComplexity
