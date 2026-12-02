import LongTails.Algorithms.RadiusAdaptiveDamping
import LongTails.Proofs.SymmetricGeneralizedDescent

open Set InnerProductSpace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RadiusAdaptiveEnergy

open Algorithms.RadiusAdaptiveDamping Setups.SegmentGeneralizedSmoothConvex
open SymmetricGeneralizedDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma trial_pos {C θ A : ℝ} (hc : 0 < C) : 0 < trial C θ A := by
  exact lt_min ((show 0 < floorWeight C θ by unfold floorWeight; positivity).trans_le
    (le_max_left _ _)) (hc.trans_le (le_max_left _ _))

lemma rebate_nonneg {L0 L1 θ G : ℝ} (h1 : 0 ≤ L1) (hθ : 0 ≤ θ) (hG : 0 ≤ G) :
    0 ≤ rebate L0 L1 θ G := by
  unfold rebate
  split <;> positivity

lemma accepted_pos {L0 L1 θ A t G : ℝ} (h0 : 0 < L0) (h1 : 0 ≤ L1) (hθ : 0 ≤ θ)
    (hA : 0 ≤ A) (ht : 0 < t) (hG : 0 ≤ G) : 0 < accepted L0 L1 θ A t G := by
  exact lt_min ht (add_pos_of_pos_of_nonneg (by positivity) (rebate_nonneg h1 hθ hG))

lemma scale_one (k : ℕ) : 1 ≤ scale k := by
  unfold scale
  linarith [Real.sqrt_nonneg k]

lemma support_rebate {f : E → ℝ} {L0 L1 θ : ℝ} {u : E} (H : Regular L0 L1 f)
    (hu : IsMinOn f univ u) (h0 : 0 < L0) (h1 : 0 ≤ L1) (hθ : 1 ≤ θ) (y : E) :
    f y + ⟪gradient f y, u - y⟫ + rebate L0 L1 θ ‖gradient f y‖ * ‖gradient f y‖ ^ 2 ≤ f u := by
  unfold rebate
  split_ifs with h
  · have hp : 0 < L1 * ‖gradient f y‖ := lt_of_lt_of_le (by positivity) h
    have hL1 : 0 < L1 := lt_of_le_of_ne h1 (fun he => by simp [← he] at hp)
    have hG : 0 < ‖gradient f y‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => by simp [← he] at hp)
    have hh := warmup_root_cut H.2.1 H.2.2.1 H.1 h0 hL1 H.2.2.2 u y hu
      (h := 2 * θ) (by linarith) ((div_le_iff₀ hL1).mpr (by linarith))
    convert hh using 1
    field_simp
  · have hh := OracleTemplate.Gradient.convex_support H.1 H.2.1 y u
    linarith

lemma descent {f : E → ℝ} {L0 L1 : ℝ} (H : Regular L0 L1 f)
    (h0 : 0 < L0) (h1 : 0 ≤ L1) (y : E) :
    let L := L0 + L1 * ‖gradient f y‖
    f (y - (1 / (4 * L)) • gradient f y) ≤ f y - ‖gradient f y‖ ^ 2 / (8 * L) := by
  dsimp only
  rcases h1.eq_or_lt with he | hpos
  · subst L1
    simp only [zero_mul, add_zero]
    have hl : ∀ x z, ‖gradient f x - gradient f z‖ ≤ (4 * L0) * ‖x - z‖ := by
      intro x z
      exact (by simpa using H.2.2.2 x z : ‖gradient f x - gradient f z‖ ≤ L0 * ‖x - z‖).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    convert OracleTemplate.Gradient.descent (by positivity : 0 < 4 * L0) H.2.1 hl y using 1
    ring_nf
  · have hh := normalized_descent H.2.1 H.2.2.1 h0 hpos H.2.2.2 y
    apply hh.trans
    have hL : 0 < L0 + L1 * ‖gradient f y‖ := by positivity
    field_simp
    nlinarith [sq_nonneg ‖gradient f y‖]

lemma step_energy {f : E → ℝ} {L0 L1 : ℝ} {u : E} (H : Regular L0 L1 f)
    (hu : IsMinOn f univ u) (h0 : 0 < L0) (h1 : 0 ≤ L1) (s : State E) (hA : 0 ≤ s.A) :
    let y := point L0 s
    let g := gradient f y
    let n := advance L0 L1 s g
    n.A * (f n.x - f u) + ‖n.v - u‖ ^ 2 / 2 + (n.A - s.A) ^ 2 * ‖g‖ ^ 2 / 2 ≤
      s.A * (f s.x - f u) + ‖s.v - u‖ ^ 2 / 2 := by
  let θ := scale s.k
  let A := s.A
  let t := trial (1 / (16 * L0)) θ A
  let y := point L0 s
  let g := gradient f y
  let G := ‖g‖
  let L := L0 + L1 * G
  let P := rebate L0 L1 θ G
  let b := accepted L0 L1 θ A t G
  let w := b / t
  let z := y - (1 / (4 * L)) • g
  have hθ := scale_one s.k
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have ht : 0 < t := trial_pos (by positivity)
  have hb : 0 < b := accepted_pos h0 h1 hθ0 hA ht (norm_nonneg _)
  have hbt : b ≤ t := min_le_left _ _
  have hw : 0 ≤ w := div_nonneg hb.le ht.le
  have hw1 : w ≤ 1 := (div_le_one ht).mpr hbt
  have hwt : w * t = b := div_mul_cancel₀ b ht.ne'
  have hL : 0 < L := add_pos_of_pos_of_nonneg h0 (mul_nonneg h1 (norm_nonneg _))
  have hAb : 0 < A + b := add_pos_of_nonneg_of_pos hA hb
  have hAt : 0 < A + t := add_pos_of_nonneg_of_pos hA ht
  have hwA : 0 ≤ (1 - w) * A := mul_nonneg (sub_nonneg.mpr hw1) hA
  have hwT := mul_nonneg hw hAt.le
  let x' := (((1 - w) * A) / (A + b)) • s.x + ((w * (A + t)) / (A + b)) • z
  have hc := H.1.2 (mem_univ s.x) (mem_univ z) (div_nonneg hwA hAb.le) (div_nonneg hwT hAb.le)
    (show ((1 - w) * A) / (A + b) + (w * (A + t)) / (A + b) = 1 by
      rw [← add_div, div_eq_one_iff_eq hAb.ne']; linarith)
  have hx : (A + b) * f x' ≤ (1 - w) * A * f s.x + w * (A + t) * f z := by
    change f x' ≤ _ at hc
    simp only [smul_eq_mul] at hc
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at hc
    linarith only [(le_div_iff₀ hAb).mp hc]
  have hdesc : f z ≤ f y - G ^ 2 / (8 * L) := descent H h0 h1 y
  have hsupp : ⟪g, s.x - y⟫ ≤ f s.x - f y := OracleTemplate.Gradient.convex_support H.1 H.2.1 y s.x
  have hrev : f y + ⟪g, u - y⟫ + P * G ^ 2 ≤ f u := support_rebate H hu h0 h1 hθ y
  have hxy : A * ⟪g, s.x - y⟫ = t * ⟪g, y - s.v⟫ := by
    dsimp only [y, point, blend]
    change A * ⟪g, s.x - ((A / (A + t)) • s.x + (t / (A + t)) • s.v)⟫ =
      t * ⟪g, (A / (A + t)) • s.x + (t / (A + t)) • s.v - s.v⟫
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    field_simp
    ring
  have huv : ⟪g, u - y⟫ + ⟪g, y - s.v⟫ = -⟪g, s.v - u⟫ := by
    rw [← inner_add_right, ← inner_neg_right]; congr 1; abel
  have hd : ‖s.v - b • g - u‖ ^ 2 = ‖s.v - u‖ ^ 2 - 2 * b * ⟪g, s.v - u⟫ + b ^ 2 * G ^ 2 := by
    rw [show s.v - b • g - u = (s.v - u) - b • g by abel, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, abs_of_pos hb, real_inner_smul_right, real_inner_comm]
    dsimp only [G]; ring
  have hbmax : b ≤ (A / t + 1) / (8 * L) + P := min_le_right _ _
  have hcap : b * b ≤ w * (A + t) / (8 * L) + b * P := by
    have he : b * ((A / t + 1) / (8 * L) + P) = w * (A + t) / (8 * L) + b * P := by
      dsimp [w]; field_simp
    exact (mul_le_mul_of_nonneg_left hbmax hb.le).trans_eq he
  change (A + b) * (f x' - f u) + ‖s.v - b • g - u‖ ^ 2 / 2 +
    (A + b - A) ^ 2 * G ^ 2 / 2 ≤ A * (f s.x - f u) + ‖s.v - u‖ ^ 2 / 2
  rw [hd]
  have hcross : w * A * ⟪g, s.x - y⟫ = b * ⟪g, y - s.v⟫ := by
    rw [mul_assoc, hxy, ← mul_assoc, hwt]
  have hcost : w * (A + t) * (G ^ 2 / (8 * L)) =
      (w * (A + t) / (8 * L)) * G ^ 2 := by ring
  have hcoef : w * (A + t) = w * A + b := by rw [mul_add, hwt]
  nlinarith only [hx, mul_le_mul_of_nonneg_left hdesc hwT,
    mul_le_mul_of_nonneg_left hsupp (mul_nonneg hw hA),
    mul_le_mul_of_nonneg_left hrev hb.le, hcross, congrArg (b * ·) huv, hcost,
    mul_le_mul_of_nonneg_right hcap (sq_nonneg G), congrArg (· * f y) hcoef]

end LongTails.Proofs.RadiusAdaptiveEnergy
