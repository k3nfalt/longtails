import LongTails.Proofs.AdaptiveGeometryProgress

open Matrix LongTails.Setups.HiddenGeometry LongTails.Algorithms.AdaptiveGeometry

namespace LongTails.Proofs.AdaptiveGeometry

variable {d : ℕ} {p : Geometry} {f : Point p.d → ℝ} {g : Point p.d → Point p.d} {u : Point p.d}

noncomputable def step (oracle : Point d → Point d) (s : State d) : State d :=
  let v := oracle (probe s)
  update s v (oracle (trial (probe s) s.F v))

lemma epoch_bound (hp : Valid p) (m : Model p f g u) {T : ℕ}
    (hs : p.ρ ≤ scale p.R p.ε T) (k : ℕ) :
    Bound p f u (scale p.R p.ε T) k ((step g)^[k] (start p.d p.R p.ε T)) := by
  induction k with
  | zero =>
    have hσ := hp.2.2.1.trans_le hs
    have hv := volume_start hσ hp.2.2.2.1
    refine ⟨PosDef.one.smul hσ, fun _ => le_rfl, ?_, ?_⟩
    · simp [start, hv, info]
    · simp only [Function.iterate_zero_apply, start, energy, mass, hv, info, smul_mulVec,
        one_mulVec, dotProduct_smul, smul_eq_mul, zero_dotProduct, Nat.cast_zero]
      linarith [mul_le_mul_of_nonneg_left m.radius hσ.le]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact progress hp m hs ih _ _ rfl rfl

noncomputable def threshold (p : Geometry) : ℝ :=
  8 * info p + 16 * Real.sqrt ((p.ρ * p.R ^ 2 + info p * p.B) / p.ε)

lemma threshold_pos (hp : Valid p) : 0 < threshold p := by
  have ⟨hR, he, hρ, _, hB⟩ := hp
  have h := info_nonneg hp
  unfold threshold
  positivity

lemma epoch_accuracy (hp : Valid p) (m : Model p f g u) {T : ℕ} (hT : threshold p ≤ T) :
    f ((step g)^[T] (start p.d p.R p.ε T)).y - f u ≤ p.ε := by
  have hJ := info_nonneg hp
  have ⟨hR, he, hρ, hP, hB⟩ := hp
  have ht := (threshold_pos hp).trans_le hT
  let σ := scale p.R p.ε T
  have hσ : σ * p.R ^ 2 = p.ε * (T : ℝ) ^ 2 / 256 := by
    unfold σ scale
    field_simp
  have h1 : 8 * info p ≤ T := by
    unfold threshold at hT
    linarith [Real.sqrt_nonneg ((p.ρ * p.R ^ 2 + info p * p.B) / p.ε)]
  have h2 : p.ρ * p.R ^ 2 + info p * p.B ≤ σ * p.R ^ 2 := by
    have h3 : Real.sqrt ((p.ρ * p.R ^ 2 + info p * p.B) / p.ε) ≤ (T : ℝ) / 16 := by
      unfold threshold at hT
      linarith
    rw [Real.sqrt_le_iff] at h3
    rw [hσ]
    linarith [(div_le_iff₀ he).mp h3.2]
  have hs : p.ρ ≤ σ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hR)
    linarith [mul_nonneg hJ hB]
  let s := (step g)^[T] (start p.d p.R p.ε T)
  have b : Bound p f u σ T s := epoch_bound hp m hs T
  have hv := volume_nonneg b.pd (hP.smul (hρ.le.trans hs))
  have ht' : (T : ℝ) / 2 ≤ s.t := by linarith [b.count]
  have hm : (T : ℝ) ^ 2 / 64 ≤ 2 * mass s.t := by
    unfold mass
    nlinarith [pow_le_pow_left₀ (by positivity) ht' 2]
  change f s.y - f u ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (T : ℝ) ^ 2 / 64 by positivity)
  have hl := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (m.minimum s.y))
  linarith [energy_lower f u s b.pd, b.gap, mul_nonneg hB hv,
    mul_nonneg hρ.le (sq_nonneg p.R), mul_nonneg he.le (sq_nonneg (T : ℝ))]

end LongTails.Proofs.AdaptiveGeometry
