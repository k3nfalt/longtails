import LongTails.Algorithms.TimedLocal
import LongTails.Proofs.TimedLocalEnergy

open LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients

namespace LongTails.Proofs.TimedLocal

structure Tuning (p : Params) (K : ℕ) (q : ℝ) : Prop extends Valid p where
  steps : 0 < K
  pos : 0 < q
  curvature : 64 * p.L * q ≤ (K : ℝ)^2
  stability : 8192 * q^2 * p.S^2 ≤ K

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

variable {p : Params} {K : ℕ} {q : ℝ}

lemma next_pos (h : Tuning p K q) (t i : ℕ) :
    0 < scale q t * mass K (i+1) := by
  have := h.pos
  have := h.steps
  unfold scale height mass
  positivity

lemma smooth_step (h : Tuning p K q) (t i : ℕ) :
    4 * p.L * (weight K i * speed q t)^2 ≤ scale q t * mass K (i+1) := by
  have hl := h.smooth
  have hk := h.steps
  have hq := h.pos
  have h1 := mul_le_mul_of_nonneg_right (show (2*(i : ℝ)+1)^2 ≤
    4*((i : ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    (show 0 ≤ 16*p.L*q by positivity)
  have h2 := mul_le_mul_of_nonneg_right h.curvature (sq_nonneg ((i : ℝ)+1))
  unfold scale weight speed mass height
  push_cast
  field_simp
  nlinarith only [h1, h2]

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma combine_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b)
    (x y r : E) :
    (a+b)*‖(a+b)⁻¹ • (a • x + b • y) - r‖^2 ≤ a*‖x - r‖^2 + b*‖y - r‖^2 := by
  let w := (a+b)⁻¹ • (a • x + b • y)
  have he : (a+b) • (w-r) = a • (x-r) + b • (y-r) := by
    unfold w
    rw [smul_sub, smul_inv_smul₀ hp.ne']
    module
  have hh := congrArg (fun t => ‖t‖^2) he
  simp only [norm_add_sq_real, real_inner_smul_left, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hh
  have hs := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖(x-r)-(y-r)‖)
  rw [norm_sub_sq_real] at hs
  apply le_of_mul_le_mul_left _ hp
  change (a+b)*((a+b)*‖w-r‖^2) ≤ _
  linarith only [hh, hs]

lemma mass_nn (K i : ℕ) : 0 ≤ mass K i := by unfold mass; positivity

lemma mean_norm (hK : 0 < K) (i : ℕ) (w u r : E) :
    mass K (i+1)*‖mean K i w u - r‖^2 ≤
      mass K i*‖w - r‖^2 + weight K i*‖u - r‖^2 := by
  unfold mean
  rw [mass_next]
  exact combine_norm (mass_nn K i) (weight_pos hK i).le
    (add_pos_of_nonneg_of_pos (mass_nn K i) (weight_pos hK i)) w u r

lemma mix_eq (hK : 0 < K) (q : ℝ) (t i : ℕ) (z w u : E) :
    (scale q t * mass K (i+1)) • mix t z (mean K i w u) =
    (scale q t * mass K i) • mix t z w + (weight K i * anchor q t) • z +
      (weight K i * speed q t) • u := by
  have hp : 0 < mass K (i+1) := by unfold mass; positivity
  have ht : 0 < height t := by unfold height; positivity
  have he : mass K (i+1) • mean K i w u = mass K i • w + weight K i • u :=
    smul_inv_smul₀ hp.ne' _
  unfold mix scale anchor speed
  rw [show q*height t^2*mass K (i+1) = q*height t*mass K (i+1)*height t by ring,
    show q*height t^2*mass K i = q*height t*mass K i*height t by ring,
    mul_smul, smul_inv_smul₀ ht.ne', mul_smul (q*height t*mass K i), smul_inv_smul₀ ht.ne',
    mul_smul (q*height t) (mass K (i+1)), smul_add (mass K (i+1)),
    smul_comm (mass K (i+1)) (2 : ℝ), he, mass_next]
  module

lemma mix_dist (t : ℕ) (z u v : E) :
    (height t)^2 * ‖mix t z u - mix t z v‖^2 = 4 * ‖u - v‖^2 := by
  have ht : 0 < height t := by unfold height; positivity
  have he : height t • (mix t z u - mix t z v) = (2 : ℝ) • (u-v) := by
    unfold mix
    rw [smul_sub, smul_inv_smul₀ ht.ne', smul_inv_smul₀ ht.ne']
    module
  have hh := congrArg (fun y => ‖y‖^2) he
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hh
  linarith only [hh]

lemma two_sq (x y z : E) : ‖x-z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖y-z‖^2 := by
  have h := sq_nonneg ‖(x-y)-(y-z)‖
  rw [norm_sub_sq_real] at h
  rw [show x-z = (x-y)+(y-z) by abel, norm_add_sq_real]
  linarith

noncomputable def reserve (K i : ℕ) : ℝ := (1 - (i : ℝ) / K) / 4

lemma reserve_drop (hK : 0 < K) (i : ℕ) :
    reserve K i = reserve K (i+1) + 1 / (4*K : ℝ) := by
  unfold reserve
  push_cast
  field_simp
  ring

lemma reserve_nn {i : ℕ} (hK : 0 < K) (hi : i ≤ K) : 0 ≤ reserve K i := by
  have h : (i : ℝ) ≤ K := by exact_mod_cast hi
  exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)) (by norm_num)

lemma coeff (h : Tuning p K q) (i : ℕ) :
    128 * (weight K i * q)^2 * p.S^2 ≤ mass K (i+1) / (16*K : ℝ) := by
  have hk := h.steps
  have h1 := mul_le_mul_of_nonneg_right (show (2*(i : ℝ)+1)^2 ≤
    4*((i : ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    (show 0 ≤ q^2*p.S^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right h.stability (sq_nonneg ((i : ℝ)+1))
  unfold weight mass
  push_cast
  field_simp
  linarith only [h1, h2]

lemma drift (h : Tuning p K q) (t : ℕ) {i : ℕ} (hi : i < K) (z v w u y c : E)
    {δ : ℝ} (hc : p.S^2 * ‖mix t z v - c‖^2 ≤ δ^2) :
    4*(weight K i * speed q t)^2 * (p.S^2 * ‖mix t z (mean K i w u) - c‖^2) +
      reserve K (i+1) * (mass K (i+1)*‖mean K i w y - v‖^2) ≤
    8*weight K i*(speed q t)^2*δ^2 +
      reserve K i * (mass K i*‖w - v‖^2) +
      ‖y - u‖^2 / 2 + 3*weight K i*‖y - v‖^2 / 4 := by
  have hk := h.steps
  have hw := weight_pos hk i
  have hm := mass_nn K i
  have hs : weight K i ≤ 1 := by
    have h1 : (i : ℝ)+1 ≤ K := by exact_mod_cast hi
    unfold weight
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (i : ℝ)]
  have hq := h.pos
  have hδ := mul_le_mul_of_nonneg_left (two_sq (mix t z (mean K i w u)) (mix t z v) c)
    (sq_nonneg p.S)
  have h1 : p.S^2 * ‖mix t z (mean K i w u) - c‖^2 ≤
      2*p.S^2*‖mix t z (mean K i w u) - mix t z v‖^2 + 2*δ^2 := by
    linarith only [hδ,hc]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*(weight K i * speed q t)^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (coeff h i) (sq_nonneg ‖mean K i w u - v‖)
  have h4 := div_le_div_of_nonneg_right (mean_norm hk i w u v) (show (0:ℝ) ≤ 16*K by positivity)
  have h5 := congrArg (fun a => 32 * (weight K i * q)^2 * p.S^2 * a) (mix_dist t z (mean K i w u) v)
  have h6 := mul_le_mul_of_nonneg_right (show weight K i ^ 2 ≤ weight K i by nlinarith)
    (show 0 ≤ 8*(speed q t)^2*δ^2 by positivity)
  have h7 : 4*(weight K i * speed q t)^2 * (p.S^2 * ‖mix t z (mean K i w u) - c‖^2) ≤
      8*weight K i*(speed q t)^2*δ^2 +
        (mass K i*‖w - v‖^2 + weight K i*‖u - v‖^2) / (16*K : ℝ) := by
    rw [div_mul_eq_mul_div] at h3
    unfold speed at *
    linarith only [h2,h3,h4,h5,h6]
  have h8 := mul_le_mul_of_nonneg_left (mean_norm hk i w y v) (reserve_nn hk hi)
  have h9 : reserve K (i+1) ≤ 1/4 := by
    unfold reserve
    linarith [show 0 ≤ ((i+1 : ℕ) : ℝ)/K by positivity]
  have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ weight K i*‖y-v‖^2 by positivity)
  have h11 := mul_le_mul_of_nonneg_left (two_sq u y v) hw.le
  rw [norm_sub_rev u y] at h11
  have h12 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have h13 := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y-u‖)
  refine (add_le_add h7 h8).trans ?_
  rw [reserve_drop hk i]
  field_simp
  linarith only [h11,h13,mul_le_mul_of_nonneg_right h10 (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_right h12 (sq_nonneg ‖y-u‖),
    mul_le_mul_of_nonneg_right h12 (show 0 ≤ weight K i*‖y-v‖^2 by positivity),
    show 0 ≤ mass K i*‖w-v‖^2 by positivity, sq_nonneg ‖y-u‖,
    show 0 ≤ weight K i*‖y-v‖^2 by positivity]

end LongTails.Proofs.TimedLocal
