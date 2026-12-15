import LongTails.Algorithms.AdaptiveGeometry
import LongTails.Proofs.BFGSLogDet

open Matrix LongTails.Setups.HiddenGeometry LongTails.Algorithms.AdaptiveGeometry
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential

namespace LongTails.Proofs.AdaptiveGeometry

variable {d : ℕ} {p : Geometry} {f : Point p.d → ℝ} {g : Point p.d → Point p.d} {u : Point p.d}

noncomputable def energy (φ : Point d → ℝ) (z : Point d) (s : State d) : ℝ :=
  2 * mass s.t * (φ s.y - φ z) + s.G ⬝ᵥ (s.F⁻¹ *ᵥ s.G) +
    2 * (s.G ⬝ᵥ z) + z ⬝ᵥ (s.F *ᵥ z)

lemma energy_lower (φ : Point d → ℝ) (z : Point d) (s : State d) (h : s.F.PosDef) :
    2 * mass s.t * (φ s.y - φ z) ≤ energy φ z s := by
  have hq := posDef_quad_nonneg h (s.F⁻¹ *ᵥ s.G + z)
  rw [mulVec_add, mulVec_inv_mulVec h, add_dotProduct, dotProduct_add, dotProduct_add,
    ← symm_dot (posDef_symm h), mulVec_inv_mulVec h, dotProduct_comm z s.G,
    dotProduct_comm _ s.G] at hq
  unfold energy
  linarith

lemma mass_add (t : ℕ) : mass (t + 1) = mass t + weight t := by
  simp only [mass, weight, Nat.cast_add, Nat.cast_one]
  ring

lemma mass_pos (t : ℕ) : 0 < mass (t + 1) := by unfold mass; positivity

lemma mass_weight (t : ℕ) : weight t ^ 2 ≤ mass (t + 1) / 8 := by
  simp only [mass, weight, Nat.cast_add, Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) t]

lemma probe_dot (s : State d) (v : Point d) :
    mass (s.t + 1) * (v ⬝ᵥ probe s) =
      mass s.t * (v ⬝ᵥ s.y) - weight s.t * (v ⬝ᵥ (s.F⁻¹ *ᵥ s.G)) := by
  rw [probe, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, mul_inv_cancel_left₀ (mass_pos _).ne']

lemma tangent_step (m : Model p f g u) (s : State p.d) :
    mass (s.t + 1) * (f (probe s) - f u) ≤ mass s.t * (f s.y - f u) -
      weight s.t * (g (probe s) ⬝ᵥ (s.F⁻¹ *ᵥ s.G) + g (probe s) ⬝ᵥ u) := by
  have h := m.tangent (probe s) s.y
  have k := m.tangent (probe s) u
  rw [dotProduct_sub] at h k
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ mass s.t by unfold mass; positivity)
  have h2 := mul_le_mul_of_nonneg_left k (show 0 ≤ weight s.t by unfold weight; positivity)
  have h3 := probe_dot s (g (probe s))
  rw [mass_add] at h3 ⊢
  linarith

lemma accepted (m : Model p f g u) (s : State p.d) (hF : s.F.PosDef)
    (v w : Point p.d) (hv : v = g (probe s)) (hw : w = g (trial (probe s) s.F v))
    (ok : v ⬝ᵥ (s.F⁻¹ *ᵥ v) ≤ 2 * (w ⬝ᵥ (s.F⁻¹ *ᵥ v))) :
    energy f u (update s v w) ≤ energy f u s := by
  have h := m.tangent (trial (probe s) s.F v) (probe s)
  rw [← hw, trial, sub_sub_cancel, dotProduct_smul, smul_eq_mul] at h
  have hd : f (trial (probe s) s.F v) ≤ f (probe s) - (v ⬝ᵥ (s.F⁻¹ *ᵥ v)) / 16 := by
    unfold trial
    linarith
  have h1 := mul_le_mul_of_nonneg_left hd (mass_pos s.t).le
  have h2 := mul_le_mul_of_nonneg_right (mass_weight s.t) (posDef_quad_nonneg hF.inv v)
  have h3 := tangent_step m s
  rw [← hv] at h3
  have hs : s.G ⬝ᵥ (s.F⁻¹ *ᵥ v) = v ⬝ᵥ (s.F⁻¹ *ᵥ s.G) := by
    rw [← symm_dot (posDef_symm hF.inv), dotProduct_comm]
  rw [update, ite_eq_left ok]
  simp only [energy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hs]
  linarith

end LongTails.Proofs.AdaptiveGeometry
