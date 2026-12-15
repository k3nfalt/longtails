import LongTails.Proofs.AdaptiveGeometrySecant

open Matrix LongTails.Setups.HiddenGeometry LongTails.Algorithms.AdaptiveGeometry
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.AdaptiveGeometry

variable {d : ℕ} {F Q : MetricMatrix d} {r : Point d}

noncomputable def volume (F Q : MetricMatrix d) : ℝ :=
  Real.log (F + Q).det - Real.log F.det

lemma volume_nonneg (hF : F.PosDef) (hQ : Q.PosSemidef) : 0 ≤ volume F Q :=
  sub_nonneg.mpr (Real.log_le_log hF.det_pos (det_le_det_add hF hQ))

lemma volume_start {σ : ℝ} (hσ : 0 < σ) (hQ : Q.PosSemidef) :
    volume (σ • (1 : MetricMatrix d)) (σ • Q) = Real.log (1 + Q).det := by
  have h : 0 < (1 + Q).det := (PosDef.one.add_posSemidef hQ).det_pos
  rw [volume, ← smul_add, det_smul_fin, det_smul_fin, det_one, mul_one,
    Real.log_mul (pow_pos hσ d).ne' h.ne']
  ring

lemma learn_psd (hq : 0 < r ⬝ᵥ (F⁻¹ *ᵥ r)) :
    ((r ⬝ᵥ (F⁻¹ *ᵥ r))⁻¹ • vecMulVec r r).PosSemidef := by
  have h : (vecMulVec r r).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star r
  exact h.smul (inv_pos.mpr hq).le

lemma learn_mono (hq : 0 < r ⬝ᵥ (F⁻¹ *ᵥ r)) : LeQ F (learn F r) := by
  intro v
  have h := (learn_psd hq).dotProduct_mulVec_nonneg v
  rw [learn, add_mulVec, dotProduct_add]
  exact le_add_of_nonneg_right (by simpa using h)

lemma volume_drop (hF : F.PosDef) (hQ : Q.PosSemidef)
    (hq : 0 < r ⬝ᵥ (F⁻¹ *ᵥ r))
    (hr : 4 * (r ⬝ᵥ ((F + Q)⁻¹ *ᵥ r)) ≤ r ⬝ᵥ (F⁻¹ *ᵥ r)) :
    volume (learn F r) Q + 1 / 4 ≤ volume F Q := by
  have hM := hF.add_posSemidef hQ
  have hq' := posDef_quad_nonneg hM.inv r
  let a := (r ⬝ᵥ (F⁻¹ *ᵥ r))⁻¹ * (r ⬝ᵥ ((F + Q)⁻¹ *ᵥ r))
  have ha : a ≤ 1 / 4 := by
    unfold a
    rw [inv_mul_le_iff₀ hq]
    linarith
  have ha' : 0 < 1 + a := by dsimp [a]; positivity
  have hdet : (learn F r).det = F.det * 2 := by
    rw [learn, det_add_rankOne F ((isUnit_iff_isUnit_det _).mp hF.isUnit), inv_mul_cancel₀ hq.ne']
    ring
  have hd : (learn F r + Q).det = (F + Q).det * (1 + a) := by
    rw [learn, add_right_comm, det_add_rankOne (F + Q) ((isUnit_iff_isUnit_det _).mp hM.isUnit)]
  rw [volume, volume, hdet, hd, Real.log_mul hM.det_pos.ne' ha'.ne',
    Real.log_mul hF.det_pos.ne' (by norm_num)]
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h2
  linarith [Real.log_le_sub_one_of_pos ha']

end LongTails.Proofs.AdaptiveGeometry
