import LongTails.Proofs.SignedMellin
import LongTails.Proofs.SignedResidual

noncomputable section

open Real MeasureTheory intervalIntegral Filter
open LongTails.Proofs.SignedGrid

namespace LongTails.Proofs.SignedMellin

def fee (t u : ℝ) : ℝ := min (max (-u) 0 / t^2) 1

def signal (t u x : ℝ) : ℝ := kernel (√u) x + fee t u / 5

def bill (t : ℝ) (h : List ℝ) : ℝ := (h.map (fee t)).sum

def potential (t : ℝ) (h : List ℝ) : ℝ := (h.map fun u => F t (√u)).sum

def charges (t : ℝ) (h : List ℝ) (x : ℝ) : ℝ := (h.map fun u => signal t u x).sum

lemma fee_range (t u : ℝ) : 0 ≤ fee t u ∧ fee t u ≤ 1 :=
  ⟨le_min (div_nonneg (le_max_right _ _) (sq_nonneg _)) zero_le_one, min_le_right _ _⟩

lemma one_charge {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc t (2*t)) (u : ℝ)
    (hn : x ≠ √u) :
    1 - u * (x^2)⁻¹ ≠ 0 ∧ signal t u x ≤ log (1 - u * (x^2)⁻¹) := by
  have hp := ht.trans_le hx.1
  unfold signal
  rcases le_total 0 u with hu|hu
  · have hz : fee t u = 0 := by
      simp [fee, max_eq_right (neg_nonpos.mpr hu)]
    rw [hz, zero_div, add_zero, kernel_eq hp (sqrt_nonneg _) hn, sq_sqrt hu]
    refine ⟨fun h => hn ?_, le_rfl⟩
    rw [← div_eq_mul_inv] at h
    have hu' := (div_eq_one_iff_eq (by positivity : x^2 ≠ 0)).mp (sub_eq_zero.mp h).symm
    rw [hu', sqrt_sq hp.le]
  · have ha : 0 ≤ -u * (x^2)⁻¹ := mul_nonneg (by linarith) (by positivity)
    have h1 : 0 < 1 - u * (x^2)⁻¹ := by linarith
    refine ⟨h1.ne', ?_⟩
    rw [sqrt_eq_zero_of_nonpos hu, show kernel 0 x = 0 by unfold kernel; simp; ring, zero_add]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos h1)
    have h2 : fee t u * x^2 ≤ 4 * (-u) := by
      have hh : fee t u ≤ -u / t^2 := by
        unfold fee
        rw [max_eq_left (by linarith : 0 ≤ -u)]
        exact min_le_left _ _
      calc
        _ ≤ (-u / t^2) * (4 * t^2) :=
          mul_le_mul hh (by nlinarith [hx.2]) (sq_nonneg _) (by
            exact div_nonneg (by linarith) (sq_nonneg _))
        _ = _ := by field_simp
    have h3 := mul_le_mul_of_nonneg_right (fee_range t u).2 (by linarith : 0 ≤ -u)
    rw [← one_div (1 - u * (x^2)⁻¹), le_sub_comm, div_le_iff₀ h1]
    field_simp
    linarith

lemma charge_ae {t : ℝ} (ht : 0 < t) (h : List ℝ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc t (2*t))),
    residual (x^2)⁻¹ h ≠ 0 ∧ charges t h x ≤ log (residual (x^2)⁻¹ h) := by
  induction h with
  | nil => simp [charges, SignedGrid.residual]
  | cons u us ih =>
    have hn : ∀ᵐ x ∂(volume.restrict (Set.Icc t (2*t))), x ≠ √u :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ih, hn, ae_restrict_mem measurableSet_Icc] with x hex hx hx'
    have h1 := one_charge ht hx' u hx
    change (1 - u * (x^2)⁻¹) * residual (x^2)⁻¹ us ≠ 0 ∧
      signal t u x + charges t us x ≤ log ((1 - u * (x^2)⁻¹) * residual (x^2)⁻¹ us)
    rw [log_mul h1.1 hex.1]
    exact ⟨mul_ne_zero h1.1 hex.1, add_le_add h1.2 hex.2⟩

lemma charge_integral (t : ℝ) (h : List ℝ) :
    IntervalIntegrable (charges t h) volume t (2*t) ∧
    (∫ x in t..2*t, charges t h x) =
      potential (2*t) h - potential t h + t * bill t h / 5 := by
  induction h with
  | nil =>
    refine ⟨intervalIntegrable_const, ?_⟩
    simp [charges, potential, bill]
  | cons u us ih =>
    have hi : IntervalIntegrable (signal t u) volume t (2*t) :=
      (integ _ _ _).add intervalIntegrable_const
    refine ⟨hi.add ih.1, ?_⟩
    rw [show charges t (u :: us) = fun x => signal t u x + charges t us x from rfl,
      integral_add hi ih.1, ih.2]
    unfold signal
    rw [integral_add (integ _ _ _) intervalIntegrable_const, primitive,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [potential, bill, List.map_cons, List.sum_cons]
    ring

lemma cont_residual (h : List ℝ) : Continuous (fun x => residual x h) := by
  induction h with
  | nil => exact continuous_const
  | cons u us ih => exact (continuous_const.sub (continuous_const.mul continuous_id)).mul ih

def energy (t : ℝ) (h : List ℝ) := ∫ x in t..2*t, (residual (x^2)⁻¹ h)^2

lemma band {t : ℝ} (ht : 0 < t) (h : List ℝ) :
    potential (2*t) h - potential t h + t * bill t h / 5 ≤ energy t h := by
  have hh : t ≤ 2*t := by linarith
  have hc : ContinuousOn (fun x : ℝ => (residual (x^2)⁻¹ h)^2) (Set.uIcc t (2*t)) := by
    rw [Set.uIcc_of_le hh]
    exact ((cont_residual h).comp_continuousOn
      ((continuousOn_id.pow 2).inv₀ (fun x hx =>
        (sq_pos_of_pos (ht.trans_le hx.1)).ne'))).pow 2
  rw [← (charge_integral t h).2]
  apply integral_mono_ae_restrict hh (charge_integral t h).1 hc.intervalIntegrable
  filter_upwards [charge_ae ht h] with x hx
  refine hx.2.trans ?_
  rw [← log_abs]
  exact (log_le_sub_one_of_pos (abs_pos.mpr hx.1)).trans
    (by nlinarith [sq_abs (residual (x^2)⁻¹ h), sq_nonneg (|residual (x^2)⁻¹ h| - 1)])

end LongTails.Proofs.SignedMellin
