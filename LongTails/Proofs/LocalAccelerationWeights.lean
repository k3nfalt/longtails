import LongTails.Algorithms.LocalAcceleration
import LongTails.Proofs.LocalAccelerationEnergy

open LongTails.Algorithms.LocalAcceleration
open LongTails.Setups.IntermittentPairedGradients

namespace LongTails.Proofs.LocalAcceleration

structure Tuning (p : Params) (q : ℝ) : Prop extends Valid p where
  pos : 0 < q
  curvature : 128 * p.L * q ≤ (p.K : ℝ)^2
  stability : 320 * p.V * q ≤ p.K

lemma weight_pos {K : ℕ} (hK : 0 < K) (i : ℕ) : 0 < weight K i := by
  unfold weight
  positivity

lemma mass_next (K i : ℕ) : mass K (i+1) = mass K i + weight K i := by
  unfold mass weight
  push_cast
  ring

lemma mass_full {K : ℕ} (hK : 0 < K) : mass K K = 1 := by
  unfold mass
  exact div_self (by positivity)

lemma weight_bound {K i : ℕ} (hi : i < K) : weight K i * K ≤ 2 := by
  have hk : 0 < K := Nat.zero_lt_of_lt hi
  have hi' : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
  unfold weight
  field_simp
  linarith

lemma scale_split (q : ℝ) (t K i : ℕ) :
    scale q t * mass K (i+1) =
      scale q t * mass K i + weight K i * anchor q t + weight K i * speed q t := by
  rw [mass_next]
  unfold scale speed anchor height
  ring

variable {p : Params} {q : ℝ}

lemma next_pos (h : Tuning p q) (t i : ℕ) :
    0 < scale q t * mass p.K (i+1) := by
  have := h.pos
  have := h.steps
  unfold scale height mass
  positivity

lemma smooth_step (h : Tuning p q) (t i : ℕ) :
    2 * p.L * (weight p.K i * speed q t)^2 ≤ scale q t * mass p.K (i+1) := by
  have hl := h.smooth
  have hk := h.steps
  have hq := h.pos
  have h1 := mul_le_mul_of_nonneg_right (show (2*(i : ℝ)+1)^2 ≤
    4*((i : ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    (show 0 ≤ 32*p.L*q by positivity)
  have h2 := mul_le_mul_of_nonneg_right h.curvature (sq_nonneg ((i : ℝ)+1))
  unfold scale weight speed mass height
  push_cast
  field_simp
  nlinarith only [h1, h2]

lemma noise_step (h : Tuning p q) (t : ℕ) {i : ℕ} (hi : i < p.K) :
    if t = 0 then 4 * p.V * (weight p.K i * speed q t)^2 ≤ weight p.K i * speed q t
    else 2 * p.V * (weight p.K i * speed q t)^2 ≤ weight p.K i * anchor q t := by
  have hq := h.pos
  have hv := h.variation
  have hw := weight_pos h.steps i
  have hb := (mul_le_mul_of_nonneg_left h.stability hw.le).trans (weight_bound hi)
  have hsmall : 160 * p.V * q * weight p.K i ≤ 1 := by linarith only [hb]
  split
  · subst t
    unfold speed height
    push_cast
    linarith only [mul_le_mul_of_nonneg_right
      (show 64 * p.V * q * weight p.K i ≤ 1 by nlinarith [show 0 ≤ p.V*q*weight p.K i by positivity])
      (show 0 ≤ 16*q*weight p.K i by positivity)]
  · rename_i ht
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    have hu : 32 * p.V * q * weight p.K i * ((t : ℝ)+4) ≤ t := by
      linarith only [ht', mul_le_mul_of_nonneg_right hsmall
        (show 0 ≤ (t : ℝ)+4 by positivity)]
    unfold speed height anchor
    unfold height
    linarith only [mul_le_mul_of_nonneg_right hu
      (show 0 ≤ q*weight p.K i*((t : ℝ)+4) by positivity)]

end LongTails.Proofs.LocalAcceleration
