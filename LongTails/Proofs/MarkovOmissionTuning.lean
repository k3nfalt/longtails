import LongTails.Setups.HighDimensionalPositiveVarianceMarkov
import LongTails.Proofs.MarkovOmissionLower
import LongTails.Proofs.MarkovParityLower

namespace LongTails.Proofs.MarkovOmission

open AbcHardOracle
open AbcHardFunction (radius)
open LongTails.Setups.MarkovSmoothNonconvex (Params)
open LongTails.Setups.HighDimensionalPositiveVarianceMarkov

lemma layout_exists {K M D d : ℕ} (h : K * (1 + M * D) ≤ d) :
    Nonempty (Layout d K M D) := by
  have hc : Fintype.card (Fin K ⊕ (Fin K × Fin M × Fin D)) ≤ Fintype.card (Fin d) := by
    simpa [Fintype.card_sum, Fintype.card_prod, mul_add] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨⟨⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩,
    ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩,
    fun i j h => by cases e.injective h⟩⟩

variable (p : Params) (hp : spec.valid p)

noncomputable def scaling (hp : spec.valid p) : Scale :=
  AbcLowerParameters.scaleOf (MarkovParityParameters.geometry p) hp.1.1 hp.1.2.1

noncomputable def rate (hp : spec.valid p) : unitInterval :=
  ⟨1/p.τ, by
    have h : 1 ≤ p.τ := hp.1.2.2.1
    exact ⟨by have : 0 < p.τ := by linarith
              positivity, (div_le_one (by linarith : 0 < p.τ)).mpr h⟩⟩

include hp

lemma prec_pos : 0 < precision p := by
  have hσ := hp.1.2.2.2.1
  have he := hp.1.2.1
  unfold precision
  positivity

lemma size_bounds :
    0 < depth p ∧ p.L*p.Δ / (22118400*p.ε^2) ≤ (depth p : ℝ) ∧
      ((depth p : ℝ)+1) ≤ p.L*p.Δ / (11059200*p.ε^2) := by
  obtain ⟨⟨hl,he,_,_,hd⟩,hg,_⟩ := hp
  let x := p.L*p.Δ / (11059200*p.ε^2)
  have hx : 6 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg p.ε]
  have hf : 6 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have heq : (depth p : ℝ) + 1 = ⌊x⌋₊ := by
    exact_mod_cast (show depth p + 1 = ⌊x⌋₊ by change ⌊x⌋₊ - 1 + 1 = _; omega)
  refine ⟨by change 0 < ⌊x⌋₊ - 1; omega, ?_, heq.le.trans (Nat.floor_le (by linarith))⟩
  rw [show p.L*p.Δ / (22118400*p.ε^2) = x/2 by unfold x; ring]
  linarith [Nat.lt_floor_add_one x]

lemma time_bound (N : ℕ) (hN : N ≤ horizon p) :
    (N : ℝ) * ((rate p hp : ℝ) + depth p * (↑(16*(horizon p+1) : ℕ) : ℝ)⁻¹) ≤
      (depth p : ℝ)/4 := by
  obtain ⟨hl,he,ht,_,hd⟩ := hp.1
  have hτ : 0 < p.τ := by linarith
  have hh : (N : ℝ) ≤ p.τ*p.L*p.Δ/(2^32*p.ε^2) :=
    (Nat.cast_le.mpr hN).trans (Nat.floor_le (by positivity))
  have h1 : (N : ℝ) * (rate p hp : ℝ) ≤ (depth p : ℝ)/8 := by
    change (N : ℝ) * (1/p.τ) ≤ _
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/p.τ)).trans
    have h := (size_bounds p hp).2.1
    field_simp at h ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (depth p) : (0:ℝ) ≤ depth p) (sq_nonneg p.ε)]
  have h2 : (N : ℝ) * (↑(16*(horizon p+1) : ℕ) : ℝ)⁻¹ ≤ 1/8 := by
    push_cast
    field_simp
    linarith [(show (N : ℝ) ≤ horizon p by exact_mod_cast hN), Nat.cast_nonneg (horizon p) (α := ℝ)]
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (depth p))]

lemma width_bounds :
    (Real.sqrt (width p))⁻¹ * (draws p * 2) * (2 * radius (depth p)) ≤ 1/16 ∧
    (depth p+1 : ℕ) * (4 * ((Real.sqrt (width p))⁻¹ * (draws p * 2)) *
      (32 * (depth p+1 : ℝ) + 1024 * (2 * radius (depth p)))) ≤ precision p := by
  let K := (depth p : ℝ) + 1
  let B := 4096*K
  let u := max (16*B) (4*K*(32*K + 1024*B) / precision p)
  have hδ := prec_pos p hp
  have hm : (0:ℝ) < width p := by unfold width; positivity
  have hn : (draws p : ℝ) * 2 * u ≤ Real.sqrt (width p) := by
    apply Real.le_sqrt_of_sq_le
    have hh := Nat.le_ceil (((draws p : ℝ)*2*u)^2)
    change _ ≤ (↑(⌈((draws p : ℝ)*2*u)^2⌉₊+1 : ℕ) : ℝ)
    push_cast
    linarith
  have hb : 2 * radius (depth p) = B := by unfold B K radius; ring
  rw [hb]
  push_cast
  constructor
  · have h1 := (mul_le_mul_of_nonneg_left (show 16*B ≤ u from le_max_left _ _)
      (by positivity : 0 ≤ (draws p : ℝ)*2)).trans hn
    field_simp
    linarith
  · have h1 := (mul_le_mul_of_nonneg_left
      (show 4*K*(32*K + 1024*B) / precision p ≤ u from le_max_right _ _)
      (by positivity : 0 ≤ (draws p : ℝ)*2)).trans hn
    change K * (4 * ((Real.sqrt (width p))⁻¹ * (draws p * 2)) * (32*K+1024*B)) ≤ precision p
    field_simp at h1 ⊢
    linarith

lemma design (N : ℕ) (hN : N ≤ horizon p) :
    Design p (depth p) (width p) (labels p) (draws p) (16*(horizon p+1)) N
      (scaling p hp) (rate p hp) (precision p) := by
  have hL := hp.1.1
  have he := hp.1.2.1
  have hδ := prec_pos p hp
  have hratio : (scaling p hp).a / (scaling p hp).lam = 60*p.ε :=
    AbcLowerParameters.amplitude_ratio (MarkovParityParameters.geometry p) hL he
  have hb : 2 * radius (depth p) = 4096*((depth p : ℝ)+1) := by unfold radius; ring
  obtain ⟨h1,h2⟩ := width_bounds p hp
  refine ⟨he,rfl,hratio,AbcLowerParameters.smoothness_eq (MarkovParityParameters.geometry p) hL he,
    ?_,Nat.succ_pos _,Nat.succ_pos _,h1,h2,?_,?_,time_bound p hp N hN,(size_bounds p hp).1,?_⟩
  · change 3*(3686400*p.ε^2/p.L)*_ ≤ _
    have hn := (size_bounds p hp).2.2
    field_simp at hn ⊢
    linarith
  · rw [hb]
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mp
    unfold draws
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  · rw [hratio]
    unfold precision
    have hσ := hp.1.2.2.2.1
    field_simp
    nlinarith [sq_nonneg p.σ]
  · have hm : (0:ℝ) < width p := by unfold width; positivity
    rw [hb, cutoff, div_pow, inv_pow, Real.sq_sqrt hm.le]
    unfold labels
    push_cast
    field_simp
    have heq := Nat.le_ceil (((depth p : ℝ)+1)^3 * (width p : ℝ)^2 * 4096^2 * 2048 * ((horizon p : ℝ)+1))
    have hn : (N : ℝ) ≤ horizon p := by exact_mod_cast hN
    linarith [mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ ((depth p : ℝ)+1)^3 * (width p : ℝ)^2)]

lemma low_limit (hσ : p.σ < 4096*p.ε) :
    ⌊p.τ * p.L * p.Δ * (max (4096*p.ε) p.σ)^2 / (2^56*p.ε^4)⌋₊ = horizon p := by
  have he := hp.1.2.1
  rw [max_eq_left hσ.le]
  unfold horizon
  congr 1
  field_simp
  ring

end LongTails.Proofs.MarkovOmission
