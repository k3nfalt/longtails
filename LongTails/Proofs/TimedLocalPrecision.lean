import LongTails.Proofs.TimedLocalEpoch
import LongTails.Proofs.DistributedQuantization

open MeasureTheory LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Proofs.DistributedQuantization

namespace LongTails.Proofs.TimedLocal

variable {p : Params} {f : Point p → ℝ} {g : Point p → p.Ω → Point p} {r : Point p}
  {μ : Measure p.Ω} {q : ℝ} {K : ℕ}

lemma tol_pos (hp : Valid p) : 0 < tolerance p :=
  div_pos hp.accuracy (mul_pos (by norm_num) hp.radius)

lemma radius_pos (hp : Valid p) : 0 < radius p := by
  have := hp.smooth
  have := hp.variation
  have := hp.radius
  have := tol_pos hp
  unfold radius
  positivity

lemma grid_range (hp : Valid p) :
    radius p ≤ spacing p * ((2 ^ width p - 1 : ℕ) : ℝ) / 2 := by
  have hd := hp.radius
  have he := hp.accuracy
  have ht := tol_pos hp
  let X := 4 * ((p.d : ℝ)+1) *
    (1 + 256*(p.L+p.S)*p.D^2/p.ε + 16384*(p.σ*p.D/p.ε)^2)
  let Y := ((p.d : ℝ)+1) * (1 + (p.L+p.S)*p.D^2/p.ε + (p.σ*p.D/p.ε)^2)
  let n := ⌈Real.logb 2 Y⌉₊
  have hs := hp.variation
  have hl := hp.smooth
  have hy : 0 < Y := by unfold Y; positivity
  have hn := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hy).mp (Nat.le_ceil (Real.logb 2 Y))
  rw [Real.rpow_natCast] at hn
  have hw : 65536 * 2^n ≤ 2 ^ width p - 1 := by
    change 65536 * 2^n ≤ 2^(17+n) - 1
    rw [pow_add]
    apply Nat.le_sub_one_of_lt
    exact Nat.mul_lt_mul_of_pos_right (by decide : 65536 < 2^17) (by positivity)
  have ha : X ≤ ((2 ^ width p - 1 : ℕ) : ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr hw)
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 65536))
    unfold X Y
    have hh : 0 ≤ ((p.d : ℝ)+1)*((p.L+p.S)*p.D^2/p.ε) := by positivity
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,Nat.cast_nonneg (α := ℝ) p.d]
  have hs : 0 < spacing p := by unfold spacing; positivity
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hs.le)
    (show (0:ℝ) ≤ 2 by norm_num))
  apply le_of_eq
  unfold X radius spacing tolerance
  field_simp
  ring

lemma read_send (p : Params) (a : ℝ) (x : Point p) :
    read p a (send p a x) =
      LongTails.Algorithms.DistributedQuantization.receive p.d (width p) a (send p a x) := by
  unfold Algorithms.TimedLocal.read send
  rw [List.take_of_length_le (message_length _ _ _ _).le]

lemma codec_meas (p : Params) (a : ℝ) :
    Measurable (fun x => read p a (send p a x)) := by
  simp_rw [read_send]
  exact measurable_roundTrip _ _ _

lemma center_meas (p : Params) : Measurable (center p) :=
  (OracleTemplate.measurable_clip _).comp (codec_meas p _)

lemma mean_meas (p : Params) : Measurable (decodeMean p) :=
  (codec_meas p _).comp (OracleTemplate.measurable_clip _)

lemma codec_error {a : ℝ} (ha : 0 < a) (x : Point p)
    (hx : ‖x‖ ≤ a * ((2 ^ width p - 1 : ℕ) : ℝ) / 2) :
    ‖read p a (send p a x) - x‖ ≤ (p.d+1 : ℝ) * a := by
  have h := message_error p.d (width p) a ha x fun i =>
    (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx
  rw [read_send]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [Nat.cast_nonneg (α := ℝ) p.d]) (sq_nonneg _))

lemma center_error (hp : Valid p) {x : Point p} (hx : ‖x‖ ≤ p.D) :
    p.S^2 * ‖x - center p x‖^2 ≤ tolerance p ^ 2 := by
  have hr := radius_pos hp
  have hd := hp.radius
  have ht := tol_pos hp
  have hs := hp.variation
  have hl := hp.smooth
  have ha : 0 < down p := by unfold down spacing; positivity
  have hb : p.D ≤ down p * ((2 ^ width p - 1 : ℕ) : ℝ) / 2 := by
    unfold down
    have hh := grid_range hp
    field_simp
    linarith only [hh]
  have he := (OracleTemplate.norm_clip_sub_le hd.le hx _).trans (codec_error ha x (hx.trans hb))
  rw [norm_sub_rev, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  apply (mul_le_mul_of_nonneg_left he hs).trans
  have hu : p.S * p.D ≤ radius p := by
    unfold radius
    nlinarith [show 0 ≤ 4*p.σ^2 / tolerance p by positivity]
  unfold down spacing
  field_simp
  linarith

lemma gradient_bound (h : Model p f g μ r) (hp : Valid p) {c : Point p} (hc : ‖c‖ ≤ p.D) :
    ‖gradient f c‖ ≤ radius p / 2 := by
  have hl := hp.smooth
  have hd := hp.radius
  have hs := hp.variation
  have ht := tol_pos hp
  have ht' := OracleTemplate.Gradient.descent hl h.grad h.smooth r
  have hz : gradient f r = 0 := by
    have hh : ‖gradient f r‖^2 / (2*p.L) ≤ 0 := by
      linarith only [ht',gap_pos h (r - (1 / p.L) • gradient f r)]
    have hx := (div_le_iff₀ (by positivity : 0 < 2*p.L)).mp hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gradient f r)])
  have hh := h.smooth c r
  rw [hz,sub_zero] at hh
  have hu := mul_le_mul_of_nonneg_left ((norm_sub_le c r).trans (add_le_add hc h.radius)) hl.le
  unfold radius
  nlinarith [show 0 ≤ 4*p.σ^2 / tolerance p by positivity]

lemma mean_error (h : Model p f g μ r) (hp : Valid p) {c : Point p} (hc : ‖c‖ ≤ p.D)
    (x : Point p) :
    ‖decodeMean p x - x‖ ≤ tolerance p/2 + ‖x - gradient f c‖^2 / (radius p/2) := by
  have ht := tol_pos hp
  have hr := radius_pos hp
  have hs : 0 < spacing p := by unfold spacing; positivity
  have he := codec_error hs (OracleTemplate.clip (radius p) x)
    ((OracleTemplate.norm_clip_le hr.le _).trans (grid_range hp))
  rw [show ((p.d : ℝ)+1)*spacing p = tolerance p/2 by unfold spacing; field_simp] at he
  have hu := norm_sub_le (decodeMean p x - OracleTemplate.clip (radius p) x) (x - OracleTemplate.clip (radius p) x)
  rw [sub_sub_sub_cancel_right] at hu
  apply hu.trans

  have hh := OracleTemplate.clip_residual_le_moment hr (by norm_num : (1:ℝ) ≤ 2)
    (gradient_bound h hp hc) x
  norm_num at hh
  exact add_le_add he hh

end LongTails.Proofs.TimedLocal
