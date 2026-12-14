import LongTails.Proofs.AgingChainProfiles

open scoped Topology

namespace LongTails.Proofs.AgingChainWall

open LongTails.Proofs.AbcChainProfiles (pos rr pos_nonneg pos_of_nonneg pos_of_nonpos)
open LongTails.Proofs.EllSmoothProfiles (rc rr_of_nonneg rc_of_nonneg rc_of_nonpos psi dpsi ddpsi
  psi_hasDerivAt dpsi_hasDerivAt psi_of_le dpsi_of_le ddpsi_of_le psi_of_ge dpsi_of_ge ddpsi_of_ge
  dpsi_nonneg dpsi_le ddpsi_abs psi_nonneg psi_le_one)
open LongTails.Proofs.EllSmoothHard (W dW ddW W_hasDerivAt dW_hasDerivAt ddW_nonneg ddW_le_one
  ddW_of_two_le dW_of_nonpos dW_of_two_le dW_nonneg dW_le_one W_nonneg)
open LongTails.Proofs.AgingChainProfiles (W_of_two_le)

noncomputable def uw (t : ℝ) : ℝ := 1 + W (t - 1)

lemma uw_ge (t : ℝ) : 1 ≤ uw t := by unfold uw; linarith [W_nonneg (t - 1)]

lemma uw_hasDerivAt (t : ℝ) : HasDerivAt uw (dW (t - 1)) t := by
  have h0 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 1
  have h : HasDerivAt (W ∘ fun x : ℝ => x - 1) (dW (t - 1) * 1) t :=
    (W_hasDerivAt (t - 1)).comp t h0
  have h' := h.const_add 1
  have e : uw = fun x => 1 + (W ∘ fun x : ℝ => x - 1) x := rfl
  rw [e]
  refine h'.congr_deriv ?_
  ring

noncomputable def Vw (t : ℝ) : ℝ := Real.sqrt (uw t) - 1

noncomputable def dVw (t : ℝ) : ℝ := dW (t - 1) / (2 * Real.sqrt (uw t))

noncomputable def ddVw (t : ℝ) : ℝ :=
  ddW (t - 1) / (2 * Real.sqrt (uw t)) - dW (t - 1) ^ 2 / (4 * uw t * Real.sqrt (uw t))

lemma sqrt_uw_ge (t : ℝ) : 1 ≤ Real.sqrt (uw t) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (uw_ge t)

lemma sqrt_uw_sq (t : ℝ) : Real.sqrt (uw t) ^ 2 = uw t :=
  Real.sq_sqrt (by linarith [uw_ge t])

lemma Vw_hasDerivAt (t : ℝ) : HasDerivAt Vw (dVw t) t := by
  have hu := uw_ge t
  have h := ((uw_hasDerivAt t).sqrt (by linarith)).sub_const 1
  exact h

lemma dVw_hasDerivAt (t : ℝ) : HasDerivAt dVw (ddVw t) t := by
  have hu := uw_ge t
  have hs := sqrt_uw_ge t
  have hsq := sqrt_uw_sq t
  have h0 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 1
  have hd : HasDerivAt (dW ∘ fun x : ℝ => x - 1) (ddW (t - 1) * 1) t :=
    (dW_hasDerivAt (t - 1)).comp t h0
  have hden := ((uw_hasDerivAt t).sqrt (by linarith)).const_mul 2
  have h := hd.div hden (by positivity)
  have e : dVw = fun x => (dW ∘ fun x : ℝ => x - 1) x / (2 * Real.sqrt (uw x)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold ddVw
  simp only [Function.comp_apply]
  field_simp
  nlinarith [hsq]

lemma dVw_nonneg (t : ℝ) : 0 ≤ dVw t := by
  unfold dVw
  exact div_nonneg (dW_nonneg _) (by have := sqrt_uw_ge t; positivity)

lemma dVw_le (t : ℝ) : dVw t ≤ 1 / 2 := by
  unfold dVw
  have hs := sqrt_uw_ge t
  rw [div_le_iff₀ (by positivity)]
  have := dW_le_one (t - 1)
  linarith

lemma Vw_of_le {t : ℝ} (h : t ≤ 1) : Vw t = 0 := by
  unfold Vw uw
  have : W (t - 1) = 0 := by
    unfold W
    rw [rc_of_nonpos (by linarith), rc_of_nonpos (by linarith), rc_of_nonpos (by linarith)]
    ring
  rw [this]; simp

lemma dVw_of_le {t : ℝ} (h : t ≤ 1) : dVw t = 0 := by
  unfold dVw
  rw [dW_of_nonpos (by linarith)]; simp

lemma Vw_nonneg (t : ℝ) : 0 ≤ Vw t := by
  unfold Vw; linarith [sqrt_uw_ge t]

lemma uw_of_ge {t : ℝ} (h : 3 ≤ t) : uw t = t - 1 := by
  unfold uw
  rw [W_of_two_le (by linarith)]
  ring

lemma ddVw_abs (t : ℝ) : |ddVw t| ≤ 3 / 4 := by
  unfold ddVw
  have hu := uw_ge t
  have hs := sqrt_uw_ge t
  have h1 := ddW_nonneg (t - 1)
  have h2 := ddW_le_one (t - 1)
  have h3 := dW_nonneg (t - 1)
  have h4 := dW_le_one (t - 1)
  have hA : 0 ≤ ddW (t - 1) / (2 * Real.sqrt (uw t)) := div_nonneg h1 (by positivity)
  have hA' : ddW (t - 1) / (2 * Real.sqrt (uw t)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hB : 0 ≤ dW (t - 1) ^ 2 / (4 * uw t * Real.sqrt (uw t)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hB' : dW (t - 1) ^ 2 / (4 * uw t * Real.sqrt (uw t)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : dW (t - 1) ^ 2 ≤ 1 := by nlinarith
    have h6 : 1 ≤ uw t * Real.sqrt (uw t) := by nlinarith
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma dVw_sq_mul_le {t : ℝ} (ht : 0 ≤ t) : dVw t ^ 2 * t ≤ 3 / 4 := by
  rcases le_total t 3 with h | h
  · have h1 := dVw_nonneg t
    have h2 := dVw_le t
    have h3 : dVw t ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 ht
    linarith
  · unfold dVw
    rw [dW_of_two_le (by linarith), div_pow, mul_pow, sqrt_uw_sq, uw_of_ge h, one_pow,
      div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
    nlinarith

lemma ddVw_mul_le {t : ℝ} (ht : 0 ≤ t) : |ddVw t| * t ≤ 9 / 4 := by
  rcases le_total t 3 with h | h
  · have h3 := mul_le_mul_of_nonneg_right (ddVw_abs t) ht
    linarith
  · have hs := sqrt_uw_ge t
    have hu := uw_of_ge h
    unfold ddVw
    rw [ddW_of_two_le (by linarith), dW_of_two_le (by linarith), hu]
    have hs' : 1 ≤ Real.sqrt (t - 1) := by rw [← hu]; exact hs
    have hpos : 0 < 4 * (t - 1) * Real.sqrt (t - 1) := by nlinarith
    simp only [zero_div, zero_sub, one_pow, abs_neg]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith

lemma dVw_far {t : ℝ} (h : 4 ≤ t) : 1 / 2 ≤ dVw t * Real.sqrt t := by
  have hu := uw_of_ge (by linarith : 3 ≤ t)
  unfold dVw
  rw [dW_of_two_le (by linarith), hu]
  have h1 : Real.sqrt (t - 1) ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
  have h2 : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

section cut

variable (R : ℝ)

noncomputable def cutArg (s : ℝ) : ℝ := (s - 4 * R ^ 2) / (24 * R ^ 2) + 1 / 2

noncomputable def cutR (s : ℝ) : ℝ := 1 - psi (cutArg R s)

noncomputable def dcutR (s : ℝ) : ℝ := -(dpsi (cutArg R s) / (24 * R ^ 2))

noncomputable def ddcutR (s : ℝ) : ℝ := -(ddpsi (cutArg R s) / (24 * R ^ 2) ^ 2)

lemma cutArg_hasDerivAt (s : ℝ) : HasDerivAt (cutArg R) (1 / (24 * R ^ 2)) s := by
  have h := (((hasDerivAt_id' s).sub_const (4 * R ^ 2)).div_const (24 * R ^ 2)).add_const
    (1 / 2 : ℝ)
  exact h

lemma cutR_hasDerivAt (s : ℝ) : HasDerivAt (cutR R) (dcutR R s) s := by
  have h := ((psi_hasDerivAt (cutArg R s)).comp s (cutArg_hasDerivAt R s)).const_sub 1
  refine h.congr_deriv ?_
  unfold dcutR; ring

lemma dcutR_hasDerivAt (s : ℝ) : HasDerivAt (dcutR R) (ddcutR R s) s := by
  have h := (((dpsi_hasDerivAt (cutArg R s)).comp s (cutArg_hasDerivAt R s)).div_const
    (24 * R ^ 2)).neg
  refine h.congr_deriv ?_
  unfold ddcutR; ring

lemma cutR_nonneg (s : ℝ) : 0 ≤ cutR R s := by
  unfold cutR; linarith [psi_le_one (cutArg R s)]

lemma cutR_le_one (s : ℝ) : cutR R s ≤ 1 := by
  unfold cutR; linarith [psi_nonneg (cutArg R s)]

variable {R} (hR : 0 < R)

include hR in
lemma cutR_of_le {s : ℝ} (h : s ≤ 4 * R ^ 2) : cutR R s = 1 := by
  have : cutArg R s ≤ 1 / 2 := by
    unfold cutArg
    have : (s - 4 * R ^ 2) / (24 * R ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  unfold cutR; rw [psi_of_le this]; ring

include hR in
lemma dcutR_of_le {s : ℝ} (h : s ≤ 4 * R ^ 2) : dcutR R s = 0 := by
  have : cutArg R s ≤ 1 / 2 := by
    unfold cutArg
    have : (s - 4 * R ^ 2) / (24 * R ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  unfold dcutR; rw [dpsi_of_le this]; simp

include hR in
lemma cutArg_ge {s : ℝ} (h : 16 * R ^ 2 ≤ s) : 1 ≤ cutArg R s := by
  unfold cutArg
  have : 1 / 2 ≤ (s - 4 * R ^ 2) / (24 * R ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

include hR in
lemma cutR_of_ge {s : ℝ} (h : 16 * R ^ 2 ≤ s) : cutR R s = 0 := by
  unfold cutR; rw [psi_of_ge (cutArg_ge hR h)]; ring

include hR in
lemma dcutR_of_ge {s : ℝ} (h : 16 * R ^ 2 ≤ s) : dcutR R s = 0 := by
  unfold dcutR; rw [dpsi_of_ge (cutArg_ge hR h)]; simp

include hR in
lemma ddcutR_of_ge {s : ℝ} (h : 16 * R ^ 2 ≤ s) : ddcutR R s = 0 := by
  unfold ddcutR; rw [ddpsi_of_ge (cutArg_ge hR h)]; simp

include hR in
lemma dcutR_nonpos (s : ℝ) : dcutR R s ≤ 0 := by
  unfold dcutR
  have := div_nonneg (dpsi_nonneg (cutArg R s)) (by positivity : (0 : ℝ) ≤ 24 * R ^ 2)
  linarith

include hR in
lemma dcutR_abs (s : ℝ) : |dcutR R s| ≤ 5 / (24 * R ^ 2) := by
  unfold dcutR
  rw [abs_neg, abs_div, abs_of_nonneg (dpsi_nonneg _), abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (dpsi_le _) (by positivity)

include hR in
lemma ddcutR_abs (s : ℝ) : |ddcutR R s| ≤ 1 / (16 * R ^ 4) := by
  unfold ddcutR
  rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (24 * R ^ 2) ^ 2)]
  have h := ddpsi_abs (cutArg R s)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg (ddpsi (cutArg R s)), pow_pos hR 4]

end cut

end LongTails.Proofs.AgingChainWall
