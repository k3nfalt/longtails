import LongTails.Proofs.BatchedOrderStatistical

open OracleTemplate LongTails.Setups.BatchedOrderConvex

namespace LongTails.Proofs.BatchedOrderLowerBudget

open BatchedOrderStatistical

lemma exponent_pos {q : ENNReal} (hq : 1 < q) : 0 < 1 - q⁻¹.toReal := by
  by_cases ht : q = ⊤
  · simp [ht]
  · have h : (1 : ℝ) < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by simp) ht).mpr hq
    rw [ENNReal.toReal_inv]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

lemma statistical_failure (p : Params) (hp : regular p) (hδ : p.δ ≤ 1 / 8)
    (he : 64 * p.ε ≤ min p.L p.G * p.R) (n : ℕ)
    (hn : n ≤ (p.G * p.R / (16 * p.ε)) ^ max (2 : ℝ) (1 - p.q⁻¹.toReal)⁻¹ *
      Real.log (1 / (2 * p.δ))) (A : Algorithm (Query p) Reply (Ball p)) :
    ∃ (f : Point p → ℝ) (o : Oracle (Query p) Reply), admissible p f o ∧
      ¬ spec.successful p f (fun s : A.Seed × ((k : ℕ) → o.Seed k) =>
        execute o A (fun _ => n) s.1 s.2) ⟨A.law.toMeasure.prod o.law.toMeasure, inferInstance⟩ := by
  have hv := hp
  obtain ⟨_, hR, _, hG0, hq, _, hε, hδ0, _⟩ := hv
  have hR' : 0 < (p.R : ℝ) := by exact_mod_cast hR
  have hL := he.trans (mul_le_mul_of_nonneg_right (min_le_left p.L p.G) hR'.le)
  have hG := he.trans (mul_le_mul_of_nonneg_right (min_le_right p.L p.G) hR'.le)
  have hGp : 0 < p.G := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hR'.le]
  let r := (1 - p.q⁻¹.toReal)⁻¹
  let t := p.G * p.R / (16 * p.ε)
  let l := Real.log (1 / (2 * p.δ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hl : 0 ≤ l := Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hmL : 2 * p.ε / p.R ≤ p.L := (div_le_iff₀ hR').mpr (by linarith)
  by_cases hr : r ≤ 2
  · let a := (2 * p.ε) / (p.G * p.R)
    let c := p.G / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have hc : 0 < c := by dsimp [c]; positivity
    have haw : a ≤ (1 / 2 : ℝ) / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hμ : c * (2 * a) = 2 * p.ε / p.R := by dsimp [a, c]; field_simp
    apply finite_failure p hp hδ (w := 1 / 2) (by norm_num) (by norm_num) ha haw hc
      (hμ ▸ hmL)
    · have hpow : (1/2 : ℝ) ^ (1 / p.q.toReal) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
      dsimp only [c]
      nlinarith [mul_le_mul_of_nonneg_left hpow hGp.le]
    · rw [hμ, div_mul_cancel₀ _ hR'.ne']
      linarith
    · change n * (32 * a ^ 2 / (1/2)) ≤ l
      have hχ : 32 * a ^ 2 / (1/2) = (t ^ 2)⁻¹ := by dsimp [a,t]; field_simp; ring
      rw [hχ, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos ht), mul_comm l]
      simpa only [max_eq_left hr, Real.rpow_two, t, l, r] using hn
  · have hr2 : 2 ≤ r := le_of_lt (lt_of_not_ge hr)
    have hα := exponent_pos hq
    let x := 8 * p.ε / (p.G * p.R)
    let w := x ^ r
    let c := 4 * p.ε / (w * p.R)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hw : 0 < w := Real.rpow_pos_of_pos hx _
    have hw1 : w < 1 := Real.rpow_lt_one hx.le hx1 (by linarith)
    have hc : 0 < c := by dsimp [c]; positivity
    have hμ : c * (2 * (w / 4)) = 2 * p.ε / p.R := by dsimp [c]; field_simp
    apply finite_failure p hp hδ hw hw1 (a := w / 4) (by positivity) le_rfl hc (hμ ▸ hmL)
    · have heq : w ^ (1 - p.q⁻¹.toReal) = x := Real.rpow_inv_rpow hx.le hα.ne'
      rw [Real.rpow_sub hw, Real.rpow_one, div_eq_iff (Real.rpow_pos_of_pos hw _).ne'] at heq
      have hi : 1 / p.q.toReal = p.q⁻¹.toReal := by simp [ENNReal.toReal_inv, one_div]
      rw [hi]
      dsimp only [c]
      apply le_of_eq
      field_simp [hw.ne', hR'.ne']
      dsimp [x] at heq
      field_simp [hGp.ne', hR'.ne'] at heq
      linarith
    · rw [hμ, div_mul_cancel₀ _ hR'.ne']
      linarith
    · change n * (32 * (w/4)^2 / w) ≤ l
      have hχ : 32 * (w/4)^2 / w = 2 * w := by field_simp; norm_num
      rw [hχ]
      have htw : t ^ r * w = (1 / 2 : ℝ) ^ r := by
        rw [show w = x ^ r by rfl, ← Real.mul_rpow ht.le hx.le, show t * x = 1/2 by dsimp [t,x]; field_simp; ring]
      have hpow : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (1/2 : ℝ))
          (by norm_num) (show 1 ≤ r by linarith)
      have hn' : (n : ℝ) ≤ t ^ r * l := by simpa only [max_eq_right hr2, t, r, l] using hn
      have hmul := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 2 * w by positivity)
      nlinarith only [hmul, mul_le_mul_of_nonneg_right (htw.le.trans hpow) hl]

end LongTails.Proofs.BatchedOrderLowerBudget
