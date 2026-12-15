import LongTails.Proofs.ExploratoryGeometry

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.ExploratoryAcceleration

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}

lemma directional_of_norm {d : ℕ} (N : Seminorm ℝ (Vec d)) {L : ℝ} (φ : Vec d → ℝ)
    (G : Vec d → Vec d) (z : Vec d)
    (h : ∀ x v, φ (x + v) ≤ φ x + G x ⬝ᵥ v + L * N v ^ 2 / 2) (x : Vec d) (s : ℝ) :
    φ (x + s • z) ≤ φ x + s * (G x ⬝ᵥ z) + L * N z ^ 2 * s ^ 2 / 2 := by
  have hv := h x (s • z)
  rw [dotProduct_smul, smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hv
  linarith

lemma secant_nonneg (h : Model p f g U) (x y : Vec p.d) :
    0 ≤ (g x - g y) ⬝ᵥ (x - y) := by
  have a := h.tangent x y
  have b := h.tangent y x
  simp only [dotProduct_sub, sub_dotProduct] at *
  linarith

lemma square_bound {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ s : ℝ, 0 ≤ b + 2 * s * a + c * s ^ 2) :
    a ^ 2 ≤ c * b := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    by_cases ha : a = 0
    · simp [ha]
    have hh := h ((-1 - b) / (2 * a))
    rw [zero_mul, add_zero, show 2 * ((-1 - b) / (2 * a)) * a = -1 - b by
      field_simp] at hh
    linarith
  have hh := h (-a / c)
  field_simp at hh
  linarith

lemma secant_ray (h : Model p f g U) (x y v : Vec p.d) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ z (s : ℝ), f (z + s • v) ≤ f z + s * (g z ⬝ᵥ v) + B * s ^ 2 / 2) :
    ((g x - g y) ⬝ᵥ v) ^ 2 ≤ B * ((g x - g y) ⬝ᵥ (x - y)) := by
  apply square_bound hB
  intro s
  have a := (h.tangent y (x + s • v)).trans (hu x s)
  have b := (h.tangent x (y + (-s) • v)).trans (hu y (-s))
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  linarith

lemma list_secant (hp : Valid p) (h : Model p f g U) (x y : Vec p.d) (i : Fin p.k) :
    dual (p.H i) (g x - g y) ^ 2 ≤ p.L i * ((g x - g y) ⬝ᵥ (x - y)) := by
  obtain ⟨v, hv, he, _⟩ := dual_peak (p.H i) (g x - g y)
  rw [← he]
  have hL := (hp.2.2.2.2.2.2 i).1
  apply secant_ray h x y v hL.le
  intro z s
  have hh := h.smooth i z (s • v)
  rw [dotProduct_smul, smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hh
  have ht := pow_le_pow_left₀ (apply_nonneg _ _) hv 2
  linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hL.le (sq_nonneg s))]

lemma at_min (hp : Valid p) (h : Model p f g U) : g U = 0 := by
  let i : Fin p.k := ⟨0, hp.1⟩
  by_contra hne
  obtain ⟨v, hv, he, _⟩ := dual_peak (p.H i) (g U)
  have hd := dual_pos (p.H i) hne
  have hL := (hp.2.2.2.2.2.2 i).1
  have hh := (h.minimum _).trans (h.smooth i U ((-dual (p.H i) (g U) / p.L i) • v))
  rw [dotProduct_smul, smul_eq_mul, he, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hh
  have ht' := pow_le_pow_left₀ (apply_nonneg _ _) hv 2
  field_simp at hh
  nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg (dual (p.H i) (g U)))]

lemma initial_bound (hp : Valid p) (h : Model p f g U) (i : Fin p.k) :
    p.a i ^ 2 ≤ p.L i * (-(g 0 ⬝ᵥ U)) := by
  have hh := list_secant hp h 0 U i
  rw [at_min hp h, sub_zero, zero_sub, dotProduct_neg, h.initial] at hh
  exact hh

lemma extra_bound (hp : Valid p) (h : Model p f g U) {u : Vec p.d} (he : Extra p f g u) :
    (g 0 ⬝ᵥ u) ^ 2 ≤ p.B * (-(g 0 ⬝ᵥ U)) := by
  rcases he with rfl | ⟨_, _, hd⟩
  · have hh := secant_nonneg h 0 U
    rw [at_min hp h, sub_zero, zero_sub, dotProduct_neg] at hh
    simpa using mul_nonneg hp.2.2.2.2.1 hh
  · have hh := secant_ray h 0 U u hp.2.2.2.2.1 hd
    rwa [at_min hp h, sub_zero, zero_sub, dotProduct_neg] at hh

end LongTails.Proofs.ExploratoryAcceleration
