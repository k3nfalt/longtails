import LongTails.Proofs.RelativeMonotoneGeometry
import LongTails.Setups.RelativeErrorMonotone

noncomputable section

open OracleTemplate.HiddenDecompositionResistance
open scoped Real

namespace LongTails.Proofs.RelativeMonotone

variable {N : ℕ} {p r μ α c R β : ℝ}

lemma Quadrature.scaled_far (q : Quadrature N p μ r) (hR : 0 < R)
    (hr : 1 / 2 ≤ r ^ N) (x : q.Space)
    (hx : x ∈ krylov q.matrix (q.matrix (R • q.root)) N) :
    R / 2 ≤ ‖R • q.root - x‖ := by
  have hsub : krylov q.matrix (q.matrix (R • q.root)) N ≤
      krylov q.matrix (q.matrix q.root) N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have he (k : ℕ) : (q.matrix : q.Space → q.Space)^[k] (q.matrix (R • q.root)) =
        R • (q.matrix : q.Space → q.Space)^[k] (q.matrix q.root) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    dsimp only
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h := q.separation _ ((krylov q.matrix (q.matrix q.root) N).smul_mem R⁻¹ (hsub hx))
  have hs := mul_le_mul_of_nonneg_left (hr.trans h) hR.le
  rw [← Real.norm_of_nonneg hR.le, ← norm_smul, smul_sub, Real.norm_of_nonneg hR.le,
    smul_inv_smul₀ hR.ne'] at hs
  linarith

lemma radius_estimates (hN : 1 ≤ N) (hp : 0 < p) (hp' : p < 1)
    (hr : r = 1 - 1 / (2 * (N : ℝ))) (hm : μ = (1 - r) ^ p / r) :
    0 < r ∧ r < 1 ∧ 1 / 2 ≤ r ^ N ∧ 0 < μ ∧ μ ≤ 2 ∧
    1 ≤ 2 * ((N : ℝ) + 1) * μ ∧ 1 ≤ 2 * (N : ℝ) ^ p * μ := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hl : 1 / 2 ≤ r := by
    rw [hr]
    have : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by gcongr; linarith
    linarith
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by rw [hr]; exact sub_lt_self _ (by positivity)
  have hpow : 1 / 2 ≤ r ^ N := by
    have h := one_add_mul_le_pow (a := r-1) (by linarith) N
    rw [add_sub_cancel] at h
    have : (N : ℝ) * (r-1) = -(1/2) := by rw [hr]; field_simp; ring
    linarith
  have hx : 0 < 1 - r := by linarith
  have hm0 : 0 < μ := by rw [hm]; positivity
  have hm1 : μ ≤ 2 := by
    rw [hm, div_le_iff₀ hr0]
    linarith [Real.rpow_le_one hx.le (show 1-r ≤ 1 by linarith) hp.le]
  have ha : 1 ≤ 2 * (N : ℝ) ^ p * μ := by
    rw [hm, ← mul_div_assoc, le_div_iff₀ hr0, mul_assoc, ← Real.mul_rpow hn'.le hx.le]
    have he : (N : ℝ) * (1-r) = 1/2 := by rw [hr]; field_simp; ring
    rw [he]
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) hp'.le
    rw [Real.rpow_one] at h
    linarith
  refine ⟨hr0, hr1, hpow, hm0, hm1, ha.trans ?_, ha⟩
  have hh := Real.rpow_le_rpow_of_exponent_le hn hp'.le
  rw [Real.rpow_one] at hh
  gcongr
  linarith

lemma tolerance (ha : 0 < α) (ha' : α < 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hm : 1 ≤ 2 * ((N : ℝ)+1) * μ) (hb : β = α*c / (4096 * ((N : ℝ)+1)^3)) :
    0 < β ∧ ((N : ℝ)+1)*β ≤ 1 / 100 ∧ 256 * ((N : ℝ)+1)*β ≤ α*c*μ^2 := by
  rw [hb]
  have hn : (1 : ℝ) ≤ N + 1 := by simp
  have hz : 0 < (N : ℝ) + 1 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right ha'.le hc.le]
  · field_simp
    nlinarith only [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1)
      (show 0 ≤ 2 * ((N : ℝ)+1) * μ by linarith) |>.mpr hm]


lemma make_data (hN : 1 ≤ N) (hp : 0 < p) (hp' : p < 1) (hR : 0 < R)
    (ha : 0 < α) (ha' : α < 1) (he : Real.sin (angle p) = α)
    (he' : Real.cos (angle p) = c) (hb : β = α*c / (4096 * ((N : ℝ)+1)^3))
    (hr : r = 1 - 1 / (2 * (N : ℝ))) (hm : μ = (1 - r) ^ p / r) :
    ∃ n ≤ 2*N + 3, ∃ d : Data (EuclideanSpace ℂ (Fin n)) N,
      d.μ = μ ∧ d.α = α ∧ d.c = c ∧ d.R = R ∧ d.β = β := by
  obtain ⟨hr0, hr1, hpow, hm0, hm1, hm2, _⟩ := radius_estimates hN hp hp' hr hm
  have hc : 0 < c := he' ▸ cos_pos hp hp'
  have hc' : c ≤ 1 := he' ▸ Real.cos_le_one (angle p)
  obtain ⟨hb0, hb1, hb2⟩ := tolerance ha ha' hc hc' hm2 hb
  obtain ⟨q⟩ := quadrature_exists N hp hr0 hr1 hm
  refine ⟨q.n, q.size, ⟨q.exactPart, q.replyPart, q.matrix, R • q.root, μ, α, c, R, β,
    hm0, hm1, ha, hc, hc', hR, hb0, hb1, hb2, ?_, q.matrix_eq, q.exactPart_inner hp hp',
    ?_, ?_, q.replyPart_bound hp hp', q.scaled_far hR hpow⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [norm_smul, q.norm_root, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  · simpa only [he'] using q.exactPart_bound hp hp'
  · simpa only [he] using q.reply_error hp hp'

lemma scales {L ε : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hε : 0 < ε) (hc : c = Real.sqrt (1 - α^2)) (hv : 64 * ε ≤ c * L * R)
    (hp : p = 2 * Real.arccos α / π)
    (hN : N = ⌊(c*L*R/(64*ε)) ^ (π/(2*Real.arccos α))⌋₊) :
    0 < p ∧ p < 1 ∧ Real.sin (angle p) = α ∧ Real.cos (angle p) = c ∧
      1 ≤ N ∧ 64 * ε * (N : ℝ)^p ≤ c*L*R := by
  have ht := Real.arccos_pos.mpr ha'
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_iff₀ Real.pi_pos]
    linarith [Real.arccos_lt_pi_div_two.mpr ha]
  have he : angle p = Real.arcsin α := by
    rw [angle, hp, Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  have h1 : 1 ≤ c*L*R/(64*ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 := Real.one_le_rpow h1 (show 0 ≤ π/(2*Real.arccos α) by positivity)
  refine ⟨hp0, hp1, by rw [he, Real.sin_arcsin (by linarith) ha'.le],
    by rw [he, Real.cos_arcsin, hc], ?_, ?_⟩
  · rw [hN]
    exact Nat.le_floor (by simpa using h2)
  · have h3 : (N : ℝ) ≤ (c*L*R/(64*ε)) ^ (π/(2*Real.arccos α)) := by
      rw [hN]; exact Nat.floor_le (by linarith)
    have h4 := Real.rpow_le_rpow (Nat.cast_nonneg N) h3 hp0.le
    rw [← Real.rpow_mul (by linarith : 0 ≤ c*L*R/(64*ε)),
      show π/(2*Real.arccos α)*p = 1 by rw [hp]; field_simp, Real.rpow_one,
      le_div_iff₀ (by positivity)] at h4
    linarith

lemma slots_rank (n N M : ℕ) :
    Module.finrank ℝ (Slots (EuclideanSpace ℂ (Fin n)) N M) = (N+1)*M*(2*n) := by
  unfold Slots EuclideanSpace
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  ring

lemma slot_count {M : ℕ} (ha : 0 < α) (hc : 0 < c)
    (hb : β = α*c / (4096 * ((N : ℝ)+1)^3))
    (hm : M = ⌈67108864 * ((N : ℝ)+1)^8 / (α*c)^2⌉₊) :
    0 < M ∧ 4 * ((N : ℝ)+1)^2 ≤ M * β^2 := by
  rw [hm, hb]
  constructor
  · positivity
  · apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
    apply le_of_eq
    field_simp
    ring

end LongTails.Proofs.RelativeMonotone
