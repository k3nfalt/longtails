import LongTails.Algorithms.AdaptiveGeometry
import LongTails.Proofs.BFGSLogDet
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

open Matrix LongTails.Setups.HiddenGeometry LongTails.Algorithms.AdaptiveGeometry
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential

namespace LongTails.Proofs.AdaptiveGeometry

variable {d : ℕ} {p : Geometry} {f : Point p.d → ℝ} {g : Point p.d → Point p.d} {u : Point p.d}

lemma directional_of_norm (N : Seminorm ℝ (Point d)) {L : ℝ} (φ : Point d → ℝ)
    (G : Point d → Point d) (z : Point d)
    (h : ∀ x v, φ (x + v) ≤ φ x + G x ⬝ᵥ v + L * N v ^ 2 / 2) (x : Point d) (s : ℝ) :
    φ (x + s • z) ≤ φ x + s * (G x ⬝ᵥ z) + L * N z ^ 2 * s ^ 2 / 2 := by
  have hv := h x (s • z)
  rw [dotProduct_smul, smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hv
  linarith

lemma secant_dir (m : Model p f g u) (x y : Point p.d) (s : ℝ) :
    0 ≤ (g x - g y) ⬝ᵥ (x - y) + 2 * s * ((g x - g y) ⬝ᵥ u) + p.B * s ^ 2 := by
  have h := (m.tangent y (x + s • u)).trans (m.directional x s)
  have k := (m.tangent x (y + (-s) • u)).trans (m.directional y (-s))
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  linarith

lemma secant_charge (hp : Valid p) (m : Model p f g u) (x y : Point p.d)
    (h : 0 < (g x - g y) ⬝ᵥ (x - y)) :
    ((g x - g y) ⬝ᵥ u) ^ 2 ≤ p.B * ((g x - g y) ⬝ᵥ (x - y)) := by
  set a := (g x - g y) ⬝ᵥ u
  set b := (g x - g y) ⬝ᵥ (x - y)
  by_cases ha : a = 0
  · rw [ha, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hp.2.2.2.2 h.le
  have hk := secant_dir m x y (-b / a)
  change 0 ≤ b + 2 * (-b / a) * a + p.B * (-b / a) ^ 2 at hk
  apply le_of_mul_le_mul_left _ h
  have hk' := mul_nonneg hk (sq_nonneg a)
  rw [add_mul, add_mul] at hk'
  field_simp at hk'
  linarith

lemma secant_matrix (m : Model p f g u) (x y v : Point p.d) :
    2 * ((g x - g y) ⬝ᵥ v) ≤ (g x - g y) ⬝ᵥ (x - y) +
      p.ρ * (v ⬝ᵥ v + v ⬝ᵥ (p.P *ᵥ v)) := by
  have h := (m.tangent y (x + -v)).trans (m.smooth x (-v))
  have k := (m.tangent x (y + v)).trans (m.smooth y v)
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, mulVec_neg, neg_dotProduct,
    dotProduct_neg] at *
  linarith

lemma failure {F : MetricMatrix d} (hF : F.PosDef) (x g h : Point d)
    (bad : ¬ g ⬝ᵥ (F⁻¹ *ᵥ g) ≤ 2 * (h ⬝ᵥ (F⁻¹ *ᵥ g))) :
    0 < (g - h) ⬝ᵥ (x - trial x F g) ∧
      4 * ((g - h) ⬝ᵥ (x - trial x F g)) < (g - h) ⬝ᵥ (F⁻¹ *ᵥ (g - h)) := by
  rw [trial, sub_sub_cancel, dotProduct_smul, smul_eq_mul]
  have h0 := posDef_quad_nonneg hF.inv g
  have h1 : 0 < (g - h) ⬝ᵥ (F⁻¹ *ᵥ g) := by rw [sub_dotProduct]; linarith
  have h2 : g ⬝ᵥ (F⁻¹ *ᵥ g) < 2 * ((g - h) ⬝ᵥ (F⁻¹ *ᵥ g)) := by
    rw [sub_dotProduct]; linarith
  have h3 := posDef_quad_nonneg hF.inv (g - h)
  have h4 := cs_posDef hF.inv (g - h) g
  constructor
  · linarith
  · apply lt_of_mul_lt_mul_left _ h1.le
    nlinarith [mul_lt_mul_of_pos_left h2 h1, mul_le_mul_of_nonneg_left h2.le h3]

end LongTails.Proofs.AdaptiveGeometry
