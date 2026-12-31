import LongTails.Proofs.PowerMarginDial

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

variable {B Q K G₀ W A C d R z : ℝ} {l : ℕ}

structure Cover (n : ℕ) (Q K W G₀ : ℝ) : Prop where
  hk : 0 ≤ K
  hw : 0 < W
  high : (n:ℝ)^2/W*G₀ ≤ Q^2
  low : (n:ℝ)^2*W/exp K*(2*(1+n)) ≤ Q^2

lemma Cover.smaller (hc : Cover n Q K W G₀) {G : ℝ} (h : G ≤ G₀) :
    Cover n Q K W G :=
  ⟨hc.hk,hc.hw,(mul_le_mul_of_nonneg_left h (by have := hc.hw; positivity)).trans hc.high,hc.low⟩

lemma Cover.upper (hc : Cover n Q K W G₀) (hq : 0 ≤ Q) (hr : 0 ≤ R) :
    Lamp.margin n Q R W G₀ K ≤ (K+64*R+2)*Q := by
  have := hc.hk
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine le_trans (add_le_add (add_le_add le_rfl hc.high) hc.low) ?_
  nlinarith [mul_nonneg (show 0 ≤ K+64*R by positivity) (sq_nonneg Q)]

lemma energy_bound (ha : 0 < A) (hz : 0 ≤ z) (hq : 0 ≤ Q)
    (hc : C ≤ 64*z^2*A^2) (hd : d ≤ z^2*A^4) (hn : n*A^2 ≤ Q^2) :
    √(n*C) + √(((l:ℝ)+1)^2/A^2 * (n*(2*d))) ≤ (8+2*(l+1))*(z*Q) := by
  rw [add_mul]
  apply add_le_add
  · apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)) ?_
    convert mul_le_mul_of_nonneg_left hn (show 0 ≤ 64*z^2 by positivity) using 1 <;> ring
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg n))
    (by positivity)) ?_
  have hh := mul_le_mul_of_nonneg_left (show 2*((n:ℝ)*A^2) ≤ 4*Q^2 by nlinarith)
    (show 0 ≤ ((l:ℝ)+1)^2*z^2 by positivity)
  convert hh using 1 <;> field_simp; ring

lemma bias_bound (ha : 0 < A) (hr : 0 ≤ R) (hd : d ≤ z^2*A^4) (hz : z^2 ≤ 1) :
    √(2*d*R^2/A^4) ≤ 2*R := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hx := hd.trans (mul_le_of_le_one_left (by positivity) hz)
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg R),
    show 0 ≤ R^2*A^4 by positivity]

namespace Strip

variable (H : Strip S h r w)

include H

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma local_charge :
    6144*F.m.δ^2*w^2/r ≤ 64*(zoom w r)^2*(price F.m h)^2 := by
  have hr := H.hr
  have hδ := F.m.hδ
  have hw := H.hw
  unfold zoom price
  field_simp
  linarith [H.hr']

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma local_drift :
    3072*F.m.δ^4*w^2 ≤ (zoom w r)^2*(price F.m h)^4 := by
  have hr := H.hr
  have hδ := F.m.hδ
  have hw := H.hw
  unfold zoom price
  field_simp
  nlinarith [pow_le_pow_left₀ hr.le H.hr' 2,sq_nonneg (h^2)]

end Strip

end LongTails.Proofs.PowerMarginBand
