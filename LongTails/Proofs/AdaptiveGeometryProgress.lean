import LongTails.Proofs.AdaptiveGeometryEnergy
import LongTails.Proofs.AdaptiveGeometryMetric

open Matrix LongTails.Setups.HiddenGeometry LongTails.Algorithms.AdaptiveGeometry
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.AdaptiveGeometry

variable {p : Geometry} {f : Point p.d → ℝ} {g : Point p.d → Point p.d} {u : Point p.d}
  {σ : ℝ} {F : MetricMatrix p.d}

lemma inverse_bound (hp : Valid p) (m : Model p f g u) (x y : Point p.d)
    (hF : F.PosDef) (hs : p.ρ ≤ σ) (hL : LeQ (σ • 1) F) :
    (g x - g y) ⬝ᵥ ((F + σ • p.P)⁻¹ *ᵥ (g x - g y)) ≤ (g x - g y) ⬝ᵥ (x - y) := by
  let v := (F + σ • p.P)⁻¹ *ᵥ (g x - g y)
  have hP := hp.2.2.2.1
  have hM := hF.add_posSemidef (hP.smul (hp.2.2.1.le.trans hs))
  have hv : (F + σ • p.P) *ᵥ v = g x - g y := mulVec_inv_mulVec hM _
  have hn : 0 ≤ v ⬝ᵥ (p.P *ᵥ v) := by simpa using hP.dotProduct_mulVec_nonneg v
  have hn' : 0 ≤ v ⬝ᵥ v := by simpa using posDef_quad_nonneg PosDef.one v
  have h1 := mul_le_mul_of_nonneg_right hs (add_nonneg hn' hn)
  have h2 := hL v
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h2
  have h3 := congrArg (fun w => v ⬝ᵥ w) hv
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v (g x - g y)] at h3
  change (g x - g y) ⬝ᵥ v ≤ _
  linarith [secant_matrix m x y v]

noncomputable def info (p : Geometry) := Real.log (1 + p.P).det

lemma info_nonneg (hp : Valid p) : 0 ≤ info p :=
  Real.log_nonneg (one_le_det_one_add hp.2.2.2.1)

structure Bound (p : Geometry) (f : Point p.d → ℝ) (u : Point p.d) (σ : ℝ)
    (k : ℕ) (s : State p.d) : Prop where
  pd : s.F.PosDef
  lower : LeQ (σ • 1) s.F
  count : (k : ℝ) + 4 * volume s.F (σ • p.P) ≤ s.t + 4 * info p
  gap : energy f u s + p.B * volume s.F (σ • p.P) ≤ σ * p.R ^ 2 + p.B * info p

lemma progress (hp : Valid p) (m : Model p f g u) (hs : p.ρ ≤ σ)
    {k : ℕ} {s : State p.d} (b : Bound p f u σ k s) (v w : Point p.d)
    (hv : v = g (probe s)) (hw : w = g (trial (probe s) s.F v)) :
    Bound p f u σ (k + 1) (update s v w) := by
  have hP := hp.2.2.2.1.smul (hp.2.2.1.le.trans hs)
  have hB := hp.2.2.2.2
  by_cases ok : v ⬝ᵥ (s.F⁻¹ *ᵥ v) ≤ 2 * (w ⬝ᵥ (s.F⁻¹ *ᵥ v))
  · have h := accepted m s b.pd v w hv hw ok
    rw [update, ite_eq_left ok] at h ⊢
    refine ⟨b.pd, b.lower, ?_, (add_le_add_left h _).trans b.gap⟩
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [b.count]
  obtain ⟨hpos, hq⟩ := failure b.pd (probe s) v w ok
  have hq0 : 0 < (v - w) ⬝ᵥ (s.F⁻¹ *ᵥ (v - w)) := by linarith
  have h1 := inverse_bound hp m (probe s) (trial (probe s) s.F v) b.pd hs b.lower
  rw [← hv, ← hw] at h1
  have h2 := volume_drop b.pd hP hq0 (by linarith)
  have h3 := secant_charge hp m (probe s) (trial (probe s) s.F v) (by rw [← hv, ← hw]; exact hpos)
  rw [← hv, ← hw] at h3
  have h4 : ((v - w) ⬝ᵥ (s.F⁻¹ *ᵥ (v - w)))⁻¹ * ((v - w) ⬝ᵥ u) ^ 2 ≤ p.B / 4 := by
    rw [inv_mul_le_iff₀ hq0]
    nlinarith [mul_le_mul_of_nonneg_left hq.le hB]
  have hpd := b.pd.add_posSemidef (learn_psd hq0)
  have h5 := inv_anti b.pd hpd (learn_mono hq0) s.G
  change s.G ⬝ᵥ ((learn s.F (v - w))⁻¹ *ᵥ s.G) ≤ _ at h5
  have h6 : u ⬝ᵥ (learn s.F (v - w) *ᵥ u) ≤ u ⬝ᵥ (s.F *ᵥ u) + p.B / 4 := by
    rw [learn, add_mulVec, smul_mulVec, vecMulVec_mulVec', smul_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, dotProduct_comm u (v - w)]
    linarith
  rw [update, ite_eq_right ok]
  refine ⟨hpd, fun z => (b.lower z).trans (learn_mono hq0 z), ?_, ?_⟩
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith [b.count]
  · have h7 := b.gap
    simp only [energy] at h7 ⊢
    linarith [mul_le_mul_of_nonneg_left h2 hB]

end LongTails.Proofs.AdaptiveGeometry
