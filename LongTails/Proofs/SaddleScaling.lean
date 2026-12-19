import LongTails.Proofs.EnvelopeScale
import LongTails.Proofs.SaddleLocalization

namespace LongTails.Proofs.SaddleScaling

open LongTails.Setups.EnvelopeSaddle EnvelopeScale ThirdOrderAffineCalculus SaddleLocalization
open scoped RealInnerProductSpace

noncomputable section

def amplitude (p : Bounds) : ℝ := 2 ^ 320 / rate p
def frequency (p : Bounds) : ℝ := level p * rate p / 2 ^ 160
def radius (p : Bounds) (m : ℕ) : ℝ := 2 ^ 75 * ((m + 1 : ℕ) + p.ε / level p)

variable {p : Bounds} {m : ℕ}

def objective (p : Bounds) (v : Fin (m + 1) → Point p.toPublic) (x : Point p.toPublic) :=
  amplitude p * value (radius p m) v (frequency p • x)

lemma amplitude_pos (hp : Regular p) : 0 < amplitude p :=
  div_pos (by positivity) (rate_pos hp)

lemma frequency_pos (hp : Regular p) : 0 < frequency p :=
  div_pos (mul_pos (level_pos hp) (rate_pos hp)) (by positivity)

lemma radius_ge (hp : Regular p) (m : ℕ) : 2 ^ 75 * (m + 1 : ℕ) ≤ radius p m :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_pos hp.grad (level_pos hp)).le) (by positivity)

lemma radius_pos (hp : Regular p) (m : ℕ) : 0 < radius p m :=
  lt_of_lt_of_le (by positivity) (radius_ge hp m)

lemma product (hp : Regular p) : amplitude p * frequency p = 2 ^ 160 * level p := by
  have hr := rate_pos hp
  unfold amplitude frequency
  field_simp

lemma product_sq (hp : Regular p) : amplitude p * frequency p ^ 2 = level p ^ 2 * rate p := by
  rw [sq, ← mul_assoc, product hp, frequency]
  ring

variable {v : Fin (m + 1) → Point p.toPublic}

lemma regularity (p : Bounds) (v : Fin (m + 1) → Point p.toPublic) :
    ContDiff ℝ 3 (objective p v) := by
  apply contDiff_const.mul
  exact (smooth _ _).comp (by fun_prop)

lemma norm_eq (hp : Regular p) (v : Fin (m + 1) → Point p.toPublic) (x : Point p.toPublic) :
    ‖gradient (objective p v) x‖ =
      2 ^ 160 * level p * ‖gradient (value (radius p m) v) (frequency p • x)‖ := by
  unfold objective
  rw [scale_gradient (smooth _ _), product hp, norm_smul,
    Real.norm_of_nonneg (mul_pos (by positivity) (level_pos hp)).le]

lemma growth (hp : Regular p) (hv : Orthonormal ℝ v) (x : Point p.toPublic) :
    ‖fderiv ℝ (fderiv ℝ (gradient (objective p v))) x‖ ≤ p.ℓ ‖gradient (objective p v) x‖ := by
  let y := frequency p • x
  let F := value (radius p m) v
  have ht := level_pos hp
  have hr := rate_pos hp
  have ha := amplitude_pos hp
  have hb := frequency_pos hp
  have hs : amplitude p * frequency p ^ 3 * 2 ^ 160 = p.ℓ (level p) := by
    rw [pow_succ, ← mul_assoc, product_sq hp, frequency, ← rate_sq hp]
    ring
  have h := norm_smul_tensor_le (amplitude p * frequency p ^ 3) (fderiv ℝ (fderiv ℝ (gradient F)) y)
  rw [abs_of_pos (by positivity)] at h
  rw [norm_eq hp]
  unfold objective
  rw [scale_third (smooth _ _)]
  refine h.trans ?_
  have hx := norm_nonneg (gradient F y)
  rcases le_total (level p) (2 ^ 160 * level p * ‖gradient F y‖) with hg | hg
  · refine (mul_le_mul_of_nonneg_left (third hv (radius_ge hp m) y) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) ^ 152 ≤ 2 ^ 160)
      (by positivity : 0 ≤ amplitude p * frequency p ^ 3)).trans
      (hs.trans_le (hp.mono ht.le (ht.le.trans hg) hg))
  · refine (mul_le_mul_of_nonneg_left (relative hv (radius_ge hp m) y) (by positivity)).trans ?_
    by_cases hz : ‖gradient F y‖ = 0
    · change _ * (_ * ‖gradient F y‖) ≤ p.ℓ (_ * ‖gradient F y‖)
      rw [hz, mul_zero, mul_zero, mul_zero]
      exact hp.nonneg
    have hratio := hp.ratio _ _ (mul_pos (mul_pos (by positivity) ht) (hx.lt_of_ne (Ne.symm hz))) hg
    apply le_of_mul_le_mul_left _ ht
    calc
      _ ≤ level p * (amplitude p * frequency p ^ 3 * (2 ^ 160 * ‖gradient F y‖)) := by
        change _ * (_ * (2 ^ 153 * ‖gradient F y‖)) ≤ _
        gcongr
        all_goals norm_num
      _ = level p * ‖gradient F y‖ * p.ℓ (level p) := by rw [← hs]; ring
      _ ≤ 2 ^ 160 * level p * ‖gradient F y‖ * p.ℓ (level p) := by
        have he := hp.pos _ ht
        gcongr
        exact le_mul_of_one_le_left ht.le (by norm_num)
      _ ≤ _ := hratio

set_option exponentiation.threshold 512 in
lemma gap_bound (hp : Regular p) (h : 10 * (m + 1 : ℕ) * 2 ^ 320 ≤ p.Δ * rate p)
    (v : Fin (m + 1) → Point p.toPublic) (x : Point p.toPublic) :
    objective p v 0 - objective p v x ≤ p.Δ := by
  unfold objective
  rw [smul_zero, ← mul_sub]
  apply (mul_le_mul_of_nonneg_left (gap _ v _) (amplitude_pos hp).le).trans
  rw [amplitude, div_mul_eq_mul_div, div_le_iff₀ (rate_pos hp)]
  linarith

lemma necessary (hp : Regular p) (hv : Orthonormal ℝ v) (x : Point p.toPublic)
    (hx : stationary p.toPublic (objective p v) x) :
    ‖frequency p • x‖ ≤ 2 * radius p m ∧
      ∀ j, 1 / 2 ^ 85 < |⟪v j, frequency p • x⟫| := by
  let y := frequency p • x
  have ht := level_pos hp
  have hd := hp.curv
  have he := hp.grad
  obtain ⟨hg, hH⟩ := hx
  rw [norm_eq hp] at hg
  have hR := radius_pos hp m
  have hy : ‖y‖ < radius p m := by
    by_contra! hn
    have hl : p.ε / level p ≤ radius p m := by
      unfold radius
      have hε := div_pos he ht
      linarith [show (0 : ℝ) ≤ (m + 1 : ℕ) by positivity]
    have hs := (div_le_iff₀ ht).mp (hl.trans hn)
    have hg' := mul_le_mul_of_nonneg_left (outside hv (radius_ge hp m) y hn)
      (show 0 ≤ 2 ^ 160 * level p by positivity)
    change 2 ^ 160 * level p * ‖gradient (value (radius p m) v) y‖ ≤ p.ε at hg
    linarith
  refine ⟨show ‖y‖ ≤ 2 * radius p m by linarith, ?_⟩
  intro j
  by_contra! hj
  change |⟪v j, y⟫| ≤ 1 / 2 ^ 85 at hj
  obtain ⟨_, h₁, h₂, _⟩ := local_jets_eq (inside v hR y hy)
  rcases (threshold hp).2 with h | h
  · change 2 ^ 160 * level p * ‖gradient (value (radius p m) v) y‖ ≤ p.ε at hg
    rw [h₁] at hg
    have hb := SaddleCore.gradient_floor hv y ⟨j, by linarith⟩
    linarith [mul_le_mul_of_nonneg_left hb ht.le]
  · have hsmall : |⟪v j, SaddleOverlay.K • y⟫| ≤ 3 / 20 := by
      rw [inner_smul_right, abs_mul, abs_of_pos (by unfold SaddleOverlay.K; positivity)]
      unfold SaddleOverlay.K
      linarith
    obtain ⟨i, hi⟩ := SaddleCore.curvature_floor hv y ⟨j, hsmall⟩
    specialize hH (v i)
    unfold objective at hH
    rw [scale_hessian (smooth _ _), product_sq hp, h, hv.norm_eq_one,
      smul_apply, inner_smul_right] at hH
    change -p.δ * (1 : ℝ) ^ 2 ≤ p.δ * ⟪v i, fderiv ℝ (gradient (value (radius p m) v)) y (v i)⟫ at hH
    rw [h₂] at hH
    linarith [mul_le_mul_of_nonneg_left hi hd.le]

end

end LongTails.Proofs.SaddleScaling
