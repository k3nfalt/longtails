import LongTails.Proofs.RelativeRootField

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeRootOracle

open RelativeRootEmbedding RelativeRootField
open MintyChainGeometry (ball ball_of_le)

noncomputable section

variable {d k : ℕ}

def candidate (δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d) :=
  x - forcing δ π x

def reply (M δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d) :=
  if ‖candidate δ π x - field M δ π x‖ ≤ 4096 / M * ‖field M δ π x‖
  then candidate δ π x else field M δ π x

lemma reply_error {M : ℝ} (hm : 4096 ≤ M) (δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d) :
    ‖reply M δ π x - field M δ π x‖ ≤ 4096 / M * ‖field M δ π x‖ := by
  unfold reply
  split
  · assumption
  · rw [sub_self, norm_zero]
    have : 0 < M := by linarith
    positivity

lemma offset_bound {M : ℝ} (hm : 4096 ≤ M) (h : ℝ) :
    |offset M h| ≤ |h| + 256 / M := by
  have hp : 0 < M := by linarith
  have hh := offset_lip hm h 0
  have he : offset M 0 = 256 / M := by
    unfold offset
    field_simp
    ring
  rw [he, sub_zero] at hh
  have ha := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [abs_of_pos (show 0 < 256 / M by positivity)] at ha
  linarith

lemma factor_error {M : ℝ} (hm : 4096 ≤ M) (h : ℝ) :
    |factor M h - 1| ≤ |h| := by
  have hp : 0 < M := by linarith
  have hz : factor M 0 = 1 := by simp [factor, abs_of_pos hp, hp.ne']
  simpa only [hz, sub_zero] using factor_lip hm h 0

lemma point_error {M δ : ℝ} (hm : 4096 ≤ M) (π : Fin (k+2) ↪ Fin d) (x : E d)
    : ‖x - forcing δ π x - field M δ π x‖ ≤ 14 * |height π x| + 256 / M := by
  let h := height π x
  have he : x - forcing δ π x - field M δ π x =
      offset M h • axis π + (factor M h - 1) • forcing δ π x := by
    unfold field h
    rw [sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, axis_norm, mul_one]
  have hb := mul_le_mul (factor_error hm h) (forcing_norm δ π x)
    (norm_nonneg _) (abs_nonneg _)
  change _ ≤ 14 * |h| + 256 / M
  linarith [offset_bound hm h]

lemma near_relative {M δ : ℝ} (hm : 4096 ≤ M) (π : Fin (k+2) ↪ Fin d) (x : E d)
    (hd : 0 ≤ δ) (hs : (k+1 : ℝ) * δ^2 ≤ 1/64)
    (hx : ‖x‖ ≤ 32) (hl : |x (axes π (Fin.last k))| ≤ δ) (hh : |height π x| ≤ 1 / M) :
    ‖x - forcing δ π x - field M δ π x‖ ≤ 4096 / M * ‖field M δ π x‖ := by
  have hp : 0 < M := by linarith
  have he : ‖x - forcing δ π x - field M δ π x‖ ≤ 270 / M := by
    linarith [point_error (δ := δ) hm π x, show 270/M = 14*(1/M)+256/M by ring]
  have hu : 270 / M ≤ 1/8 := by rw [div_le_iff₀ hp]; linarith
  have hf : 1/8 ≤ ‖field M δ π x‖ := by
    linarith [forcing_gap δ π x hd hs hx hl, norm_sub_norm_le (x - forcing δ π x) (field M δ π x)]
  refine he.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  linarith

lemma far_relative {M : ℝ} (hm : 4096 ≤ M) (δ : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d)
    (hx : 32 < ‖x‖) (hh : |height π x| ≤ ‖x‖ / M) :
    ‖x - forcing δ π x - field M δ π x‖ ≤ 4096 / M * ‖field M δ π x‖ := by
  have hp : 0 < M := by linarith
  have hu : 256/M ≤ 8 * (‖x‖ / M) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
    linarith
  have he : ‖x - forcing δ π x - field M δ π x‖ ≤ 22 * (‖x‖ / M) := by
    linarith [point_error (δ := δ) hm π x]
  have hv : 22 * (‖x‖ / M) ≤ ‖x‖ / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith
  have hf := norm_sub_norm_le (x - forcing δ π x) (field M δ π x)
  refine he.trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  linarith [forcing_norm δ π x, norm_sub_norm_le x (forcing δ π x)]

def simulate (δ : ℝ) (π : Fin (k+2) ↪ Fin d) (t : ℕ) (x : E d) :=
  x - truncated δ π t x

lemma simulate_prefix (δ : ℝ) (π ρ : Fin (k+2) ↪ Fin d) (t : ℕ) (x : E d)
    (hp : ∀ j : Fin (k+2), j.val ≤ t → π j = ρ j) :
    simulate δ π t x = simulate δ ρ t x := by
  simp only [simulate, truncated_prefix δ π ρ t x hp]

lemma far_height {M δ : ℝ} (hm : 4096 ≤ M) (hd : δ ≤ 1/M)
    (π : Fin (k+2) ↪ Fin d) (x : E d) (hx : ¬ ‖x‖ ≤ 32)
    (hh : |ball 32 x (π (Fin.last (k+1)))| ≤ δ) :
    |height π x| ≤ ‖x‖ / M := by
  have hp : 0 < M := by linarith
  have hn : 0 < ‖x‖ := by linarith
  rw [ball, ite_eq_right hx, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (div_pos (by norm_num) hn)] at hh
  rw [height, axis_inner, le_div_iff₀ hp, mul_comm]
  have he := hh.trans hd
  rw [← mul_div_right_comm, div_le_div_iff₀ hn hp] at he
  nlinarith [mul_nonneg hp.le (abs_nonneg (x (π (Fin.last (k+1)))))]

lemma reply_simulate {M δ : ℝ} (hm : 4096 ≤ M) (hd : 0 ≤ δ) (hu : δ ≤ 1/M)
    (hs : (k+1 : ℝ) * δ^2 ≤ 1/64) (π : Fin (k+2) ↪ Fin d) (t : ℕ) (ht : t ≤ k)
    (x : E d) (hp : ∀ j : Fin (k+2), t ≤ j.val → |ball 32 x (π j)| ≤ δ) :
    reply M δ π x = simulate δ π t x := by
  have hh := hp (Fin.last (k+1)) (by simp; omega)
  unfold reply candidate simulate
  rw [← forcing_eq_truncated δ π t x hp]
  apply ite_eq_left
  by_cases hx : ‖x‖ ≤ 32
  · simp only [ball_of_le 32 x hx] at hp hh
    have hl : |x (axes π (Fin.last k))| ≤ δ := hp (Fin.last k).castSucc ht
    have he : |height π x| ≤ 1 / M := by rw [height, axis_inner]; exact hh.trans hu
    exact near_relative hm π x hd hs hx hl he
  · exact far_relative hm δ π x (lt_of_not_ge hx) (far_height hm hu π x hx hh)

end

end LongTails.Proofs.RelativeRootOracle
