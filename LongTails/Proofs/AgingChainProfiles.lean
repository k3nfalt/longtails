import LongTails.Proofs.EllSmoothHard

open scoped Topology

namespace LongTails.Proofs.AgingChainProfiles

open LongTails.Proofs.AbcChainProfiles (pos rr pos_nonneg pos_of_nonneg pos_of_nonpos)
open LongTails.Proofs.EllSmoothProfiles (rc rr_hasDerivAt rc_hasDerivAt rr_nonneg rr_of_nonpos
  rr_of_nonneg rc_of_nonpos rc_of_nonneg psi dpsi ddpsi psi_hasDerivAt dpsi_hasDerivAt psi_of_le
  dpsi_of_le ddpsi_of_le psi_of_ge dpsi_of_ge ddpsi_of_ge dpsi_nonneg dpsi_le ddpsi_abs
  psi_monotone psi_nonneg psi_le_one)
open LongTails.Proofs.EllSmoothHard (W dW ddW W_hasDerivAt dW_hasDerivAt ddW_nonneg ddW_le_one
  dW_of_nonpos dW_of_two_le dW_monotone dW_nonneg dW_le_one W_nonneg)

lemma ifPos {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

lemma ifNeg {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

noncomputable def Dp (v : ℝ) : ℝ := 6 * rc (1 - v)

noncomputable def dDp (v : ℝ) : ℝ := -(6 * rr (1 - v))

noncomputable def ddDp (v : ℝ) : ℝ := 6 * pos (1 - v)

lemma Dp_hasDerivAt (v : ℝ) : HasDerivAt Dp (dDp v) v := by
  have h : HasDerivAt (fun y : ℝ => 6 * rc (1 - y)) (6 * (rr (1 - v) * -1)) v :=
    ((rc_hasDerivAt (1 - v)).comp v ((hasDerivAt_id v).const_sub 1)).const_mul 6
  refine h.congr_deriv ?_
  simp only [dDp]; ring

lemma dDp_hasDerivAt (v : ℝ) : HasDerivAt dDp (ddDp v) v := by
  have h : HasDerivAt (fun y : ℝ => -(6 * rr (1 - y))) (-(6 * (pos (1 - v) * -1))) v :=
    (((rr_hasDerivAt (1 - v)).comp v ((hasDerivAt_id v).const_sub 1)).const_mul 6).neg
  refine h.congr_deriv ?_
  simp only [ddDp]; ring

lemma Dp_eq (v : ℝ) : Dp v = pos (1 - v) ^ 3 := by simp only [Dp, rc]; ring

lemma dDp_eq (v : ℝ) : dDp v = -(3 * pos (1 - v) ^ 2) := by simp only [dDp, rr]; ring

lemma Dp_nonneg (v : ℝ) : 0 ≤ Dp v := by
  rw [Dp_eq]; exact pow_nonneg (pos_nonneg _) 3

lemma dDp_nonpos (v : ℝ) : dDp v ≤ 0 := by
  rw [dDp_eq]; nlinarith [sq_nonneg (pos (1 - v))]

lemma ddDp_nonneg (v : ℝ) : 0 ≤ ddDp v := by
  unfold ddDp; nlinarith [pos_nonneg (1 - v)]

lemma Dp_of_ge {v : ℝ} (h : 1 ≤ v) : Dp v = 0 := by
  rw [Dp_eq, pos_of_nonpos (by linarith)]; ring

lemma dDp_of_ge {v : ℝ} (h : 1 ≤ v) : dDp v = 0 := by
  rw [dDp_eq, pos_of_nonpos (by linarith)]; ring

lemma Dp_of_le {v : ℝ} (h : v ≤ 1) : Dp v = (1 - v) ^ 3 := by
  rw [Dp_eq, pos_of_nonneg (by linarith)]

lemma dDp_of_le {v : ℝ} (h : v ≤ 1) : dDp v = -(3 * (1 - v) ^ 2) := by
  rw [dDp_eq, pos_of_nonneg (by linarith)]

lemma Dp_antitone : Antitone Dp :=
  antitone_of_deriv_nonpos (fun v => (Dp_hasDerivAt v).differentiableAt)
    (fun v => by rw [(Dp_hasDerivAt v).deriv]; exact dDp_nonpos v)

lemma dDp_monotone : Monotone dDp :=
  monotone_of_deriv_nonneg (fun v => (dDp_hasDerivAt v).differentiableAt)
    (fun v => by rw [(dDp_hasDerivAt v).deriv]; exact ddDp_nonneg v)

lemma Dp_tangent (a b : ℝ) : Dp a + dDp a * (b - a) ≤ Dp b := by
  rw [Dp_eq, Dp_eq, dDp_eq]
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [pos_of_nonneg (by linarith), pos_of_nonneg (by linarith)]
    have h1 : 0 ≤ 1 - a := by linarith
    have h2 : 0 ≤ 1 - b := by linarith
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ (1 - b) + 2 * (1 - a))]
  · rw [pos_of_nonneg (by linarith), pos_of_nonpos (by linarith)]
    have h1 : 0 ≤ 1 - a := by linarith
    have h3 : 1 - a ≤ b - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 - a)), mul_nonneg (sq_nonneg (1 - a)) h1]
  · rw [pos_of_nonpos (by linarith), pos_of_nonneg (by linarith)]
    have h2 : 0 ≤ 1 - b := by linarith
    nlinarith [pow_nonneg h2 3]
  · rw [pos_of_nonpos (by linarith), pos_of_nonpos (by linarith)]
    simp

lemma Dp_quadratic {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    Dp b ≤ Dp a + dDp a * (b - a) + 3 * (b - a) ^ 2 := by
  rw [Dp_eq, Dp_eq, dDp_eq]
  rcases le_total a 1 with ha | ha
  · rw [pos_of_nonneg (by linarith : 0 ≤ 1 - b), pos_of_nonneg (by linarith : 0 ≤ 1 - a)]
    have h1 : 0 ≤ 1 - a := by linarith
    have h2 : 0 ≤ a - b := by linarith
    have h3 : (1 - b) + 2 * (1 - a) ≤ 3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (a - b))]
  · rw [pos_of_nonpos (by linarith : 1 - a ≤ 0)]
    rcases le_total b 1 with hb1 | hb1
    · rw [pos_of_nonneg (by linarith : 0 ≤ 1 - b)]
      have h2 : 0 ≤ 1 - b := by linarith
      have h3 : 1 - b ≤ a - b := by linarith
      have h4 : 1 - b ≤ 1 := by linarith
      nlinarith [mul_le_mul h3 h3 h2 (by linarith : 0 ≤ a - b),
        mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 - b))]
    · rw [pos_of_nonpos (by linarith : 1 - b ≤ 0)]
      nlinarith [sq_nonneg (b - a)]

lemma Dp_le {v : ℝ} (hv : -(3 / 128) ≤ v) : Dp v ≤ 27 / 25 := by
  have h := Dp_antitone hv
  refine h.trans ?_
  rw [Dp_of_le (by norm_num)]; norm_num

lemma dDp_abs_le {v : ℝ} (hv : -(3 / 128) ≤ v) : -dDp v ≤ 16 / 5 := by
  have h := dDp_monotone hv
  have e : dDp (-(3 / 128)) = -(3 * (1 + 3 / 128) ^ 2) := by
    rw [dDp_of_le (by norm_num)]; norm_num
  rw [e] at h
  norm_num at h ⊢
  linarith

lemma ddDp_le {v : ℝ} (hv : -(3 / 128) ≤ v) : ddDp v ≤ 13 / 2 := by
  unfold ddDp
  rcases le_total v 1 with h | h
  · rw [pos_of_nonneg (by linarith)]; linarith
  · rw [pos_of_nonpos (by linarith)]; norm_num

lemma W_of_two_le {t : ℝ} (h : 2 ≤ t) : W t = t - 1 := by
  unfold W
  rw [rc_of_nonneg (by linarith), rc_of_nonneg (by linarith), rc_of_nonneg (by linarith)]
  ring

lemma W_monotone : Monotone W :=
  monotone_of_deriv_nonneg (fun y => (W_hasDerivAt y).differentiableAt)
    (fun y => by rw [(W_hasDerivAt y).deriv]; exact dW_nonneg y)

noncomputable def clamp (y : ℝ) : ℝ := W (128 * y + 4) / 128 - 3 / 128

noncomputable def dclamp (y : ℝ) : ℝ := dW (128 * y + 4)

noncomputable def ddclamp (y : ℝ) : ℝ := 128 * ddW (128 * y + 4)

lemma clamp_hasDerivAt (y : ℝ) : HasDerivAt clamp (dclamp y) y := by
  have h0 : HasDerivAt (fun x : ℝ => 128 * x + 4) 128 y := by
    simpa using ((hasDerivAt_id y).const_mul (128 : ℝ)).add_const 4
  have h : HasDerivAt (fun x : ℝ => W (128 * x + 4) / 128 - 3 / 128)
      (dW (128 * y + 4) * 128 / 128) y :=
    (((W_hasDerivAt (128 * y + 4)).comp y h0).div_const 128).sub_const _
  refine h.congr_deriv ?_
  simp only [dclamp]; ring

lemma dclamp_hasDerivAt (y : ℝ) : HasDerivAt dclamp (ddclamp y) y := by
  have h0 : HasDerivAt (fun x : ℝ => 128 * x + 4) 128 y := by
    simpa using ((hasDerivAt_id y).const_mul (128 : ℝ)).add_const 4
  have h : HasDerivAt (dW ∘ fun x : ℝ => 128 * x + 4) (ddW (128 * y + 4) * 128) y :=
    (dW_hasDerivAt (128 * y + 4)).comp y h0
  refine h.congr_deriv ?_
  simp only [ddclamp]; ring

lemma dclamp_nonneg (y : ℝ) : 0 ≤ dclamp y := dW_nonneg _

lemma dclamp_le_one (y : ℝ) : dclamp y ≤ 1 := dW_le_one _

lemma ddclamp_nonneg (y : ℝ) : 0 ≤ ddclamp y := by
  unfold ddclamp; nlinarith [ddW_nonneg (128 * y + 4)]

lemma ddclamp_le (y : ℝ) : ddclamp y ≤ 128 := by
  unfold ddclamp; nlinarith [ddW_le_one (128 * y + 4)]

lemma clamp_of_ge {y : ℝ} (h : -(1 / 64) ≤ y) : clamp y = y := by
  unfold clamp
  rw [W_of_two_le (by linarith)]
  ring

lemma dclamp_of_ge {y : ℝ} (h : -(1 / 64) ≤ y) : dclamp y = 1 := by
  unfold dclamp
  exact dW_of_two_le (by linarith)

lemma clamp_ge (y : ℝ) : -(3 / 128) ≤ clamp y := by
  unfold clamp
  have := W_nonneg (128 * y + 4)
  linarith

lemma clamp_monotone : Monotone clamp :=
  monotone_of_deriv_nonneg (fun y => (clamp_hasDerivAt y).differentiableAt)
    (fun y => by rw [(clamp_hasDerivAt y).deriv]; exact dclamp_nonneg y)

lemma clamp_le_max (y : ℝ) : clamp y ≤ max y (-(1 / 64)) := by
  rcases le_total (-(1 / 64)) y with h | h
  · rw [clamp_of_ge h]; exact le_max_left _ _
  · have := clamp_monotone h
    rw [clamp_of_ge le_rfl] at this
    exact this.trans (le_max_right _ _)

lemma clamp_lt_of_lt {y c : ℝ} (hc : 0 ≤ c) (h : y < c) : clamp y < c := by
  have := clamp_le_max y
  rcases max_cases y (-(1 / 64)) with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at this; linarith
  · rw [e] at this; linarith

lemma eq_of_clamp_nonneg {y : ℝ} (h : 0 ≤ clamp y) : clamp y = y := by
  apply clamp_of_ge
  by_contra hc
  push Not at hc
  have := clamp_monotone hc.le
  rw [clamp_of_ge le_rfl] at this
  linarith

noncomputable def gate (y : ℝ) : ℝ := psi (4 * y)

noncomputable def dgate (y : ℝ) : ℝ := 4 * dpsi (4 * y)

noncomputable def ddgate (y : ℝ) : ℝ := 16 * ddpsi (4 * y)

lemma gate_hasDerivAt (y : ℝ) : HasDerivAt gate (dgate y) y := by
  have h0 : HasDerivAt (fun x : ℝ => 4 * x) 4 y := by
    simpa using (hasDerivAt_id y).const_mul (4 : ℝ)
  have h : HasDerivAt (fun x : ℝ => psi (4 * x)) (dpsi (4 * y) * 4) y :=
    (psi_hasDerivAt (4 * y)).comp y h0
  refine h.congr_deriv ?_
  simp only [dgate]; ring

lemma dgate_hasDerivAt (y : ℝ) : HasDerivAt dgate (ddgate y) y := by
  have h0 : HasDerivAt (fun x : ℝ => 4 * x) 4 y := by
    simpa using (hasDerivAt_id y).const_mul (4 : ℝ)
  have h : HasDerivAt (fun x : ℝ => 4 * dpsi (4 * x)) (4 * (ddpsi (4 * y) * 4)) y :=
    ((dpsi_hasDerivAt (4 * y)).comp y h0).const_mul 4
  refine h.congr_deriv ?_
  simp only [ddgate]; ring

lemma gate_of_le {y : ℝ} (h : y ≤ 1 / 8) : gate y = 0 := psi_of_le (by linarith)

lemma dgate_of_le {y : ℝ} (h : y ≤ 1 / 8) : dgate y = 0 := by
  unfold dgate; rw [dpsi_of_le (by linarith)]; ring

lemma ddgate_of_le {y : ℝ} (h : y ≤ 1 / 8) : ddgate y = 0 := by
  unfold ddgate; rw [ddpsi_of_le (by linarith)]; ring

lemma gate_of_ge {y : ℝ} (h : 1 / 4 ≤ y) : gate y = 1 := psi_of_ge (by linarith)

lemma dgate_of_ge {y : ℝ} (h : 1 / 4 ≤ y) : dgate y = 0 := by
  unfold dgate; rw [dpsi_of_ge (by linarith)]; ring

lemma ddgate_of_ge {y : ℝ} (h : 1 / 4 ≤ y) : ddgate y = 0 := by
  unfold ddgate; rw [ddpsi_of_ge (by linarith)]; ring

lemma gate_nonneg (y : ℝ) : 0 ≤ gate y := psi_nonneg _

lemma gate_le_one (y : ℝ) : gate y ≤ 1 := psi_le_one _

lemma dgate_nonneg (y : ℝ) : 0 ≤ dgate y := by
  unfold dgate; nlinarith [dpsi_nonneg (4 * y)]

lemma dgate_le (y : ℝ) : dgate y ≤ 20 := by
  unfold dgate; nlinarith [dpsi_le (4 * y)]

lemma ddgate_abs (y : ℝ) : |ddgate y| ≤ 576 := by
  unfold ddgate
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith [ddpsi_abs (4 * y)]

noncomputable def sc (m : ℕ) : ℝ := Real.sqrt ((63 + (m : ℝ)) / 64)

lemma sc_sq (m : ℕ) : sc m ^ 2 = (63 + (m : ℝ)) / 64 := by
  unfold sc
  exact Real.sq_sqrt (by positivity)

lemma sc_pos (m : ℕ) : 0 < sc m := by
  unfold sc
  exact Real.sqrt_pos.mpr (by positivity)

lemma sc_one : sc 1 = 1 := by
  unfold sc; norm_num

lemma sc_mono {m m' : ℕ} (h : m ≤ m') : sc m ≤ sc m' := by
  unfold sc
  apply Real.sqrt_le_sqrt
  have : (m : ℝ) ≤ m' := by exact_mod_cast h
  linarith

lemma one_le_sc {m : ℕ} (h : 1 ≤ m) : 1 ≤ sc m := by
  have := sc_mono h
  rwa [sc_one] at this

lemma sc_succ_sub (m : ℕ) : sc (m + 1) - sc m ≤ 1 / (128 * sc m) := by
  have h1 := sc_sq m
  have h2 := sc_sq (m + 1)
  have hp := sc_pos m
  have hm := sc_mono (Nat.le_succ m)
  rw [le_div_iff₀ (by positivity)]
  push_cast at h2
  nlinarith

end LongTails.Proofs.AgingChainProfiles
