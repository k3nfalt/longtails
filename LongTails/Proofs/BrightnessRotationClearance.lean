import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace LongTails.Proofs.BrightnessRotationClearance

lemma ae_clearance {T : ℝ} [Fact (0 < T)] (centers : ℕ → AddCircle T)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : Summable r) :
    ∀ᵐ x ∂(volume : Measure (AddCircle T)), ∃ c > (0 : ℝ), ∀ n,
      c * r n ≤ dist x (centers n) := by
  have hsum : (∑' n, volume (closedBall (centers n) (r n))) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' n, ENNReal.ofReal (2 * r n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        rw [AddCircle.volume_closedBall]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg zero_le_two (hr n).le) (hs.mul_left 2)]
        exact ENNReal.ofReal_lt_top
  have hn : ∀ᵐ x ∂(volume : Measure (AddCircle T)), ∀ n, x ≠ centers n :=
    ae_all_iff.mpr fun n => by
      rw [ae_iff]
      simpa using (AddCircle.volume_closedBall (T := T) (x := centers n) 0)
  filter_upwards [hn, ae_eventually_notMem hsum] with x hx h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hfin (k : ℕ) : ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ i < k, c * r i ≤ dist x (centers i) := by
    induction k with
    | zero => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨c,hc,hc1,hprev⟩ := ih
      let d := dist x (centers k) / r k
      have hd : 0 < d := div_pos (dist_pos.mpr (hx k)) (hr k)
      refine ⟨min c d,lt_min hc hd,(min_le_left ..).trans hc1,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (hr i).le).trans (hprev i hi)
      · exact (le_div_iff₀ (hr i)).mp (min_le_right c d)
  obtain ⟨c,hc,h1,hsmall⟩ := hfin N
  refine ⟨c,hc,fun n => ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · exact hsmall n hlt
  · have hh := hN n hge
    simp only [mem_closedBall, not_le] at hh
    exact (mul_le_of_le_one_left (hr n).le h1).trans hh.le

noncomputable def radius (a : ℝ) (k : ℕ) : ℝ :=
  let x := max 1 (k : ℝ)
  (x * (1 + Real.log x) ^ a)⁻¹

lemma radius_pos (a : ℝ) (k : ℕ) : 0 < radius a k := by
  have hx : (1 : ℝ) ≤ max 1 (k : ℝ) := le_max_left ..
  have hl := Real.log_nonneg hx
  unfold radius
  positivity

lemma radius_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (radius a) := by
  intro k j h
  have h₁ : (1 : ℝ) ≤ max 1 (k : ℝ) := le_max_left ..
  have h₂ : max 1 (k : ℝ) ≤ max 1 (j : ℝ) := max_le_max_left _ (Nat.cast_le.mpr h)
  have h₃ := Real.log_nonneg h₁
  have h₄ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  unfold radius
  apply inv_anti₀ (by positivity)
  gcongr

lemma summable_radius {a : ℝ} (ha : 1 < a) : Summable (radius a) := by
  have ha₀ := zero_lt_one.trans ha
  apply (summable_condensed_iff_of_nonneg (fun k => (radius_pos a k).le)
    (fun _ _ _ h => radius_antitone ha₀.le h)).mp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply ((Real.summable_nat_rpow_inv.mpr ha).mul_left ((Real.log 2) ^ a)⁻¹).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hx : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hx₀ := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx₀ (radius_pos a _))]
  simp only [radius,Nat.cast_pow,Nat.cast_ofNat,max_eq_right hx,Real.log_pow,mul_inv_rev]
  rw [← mul_assoc, show (2:ℝ)^k * ((1 + (k:ℝ)*Real.log 2)^a)⁻¹ * (2^k)⁻¹ =
    ((1 + (k:ℝ)*Real.log 2)^a)⁻¹ by field_simp]
  rw [← mul_inv_rev, ← Real.mul_rpow hk₀.le hlog.le]
  apply inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hk₀ hlog) a)
  exact Real.rpow_le_rpow (mul_nonneg hk₀.le hlog.le) (by linarith) ha₀.le

lemma ae_real_projection {T : ℝ} [hT : Fact (0 < T)] {P : AddCircle T → Prop}
    (hp : ∀ᵐ x ∂volume, P x) : ∀ᵐ t : ℝ ∂volume, P t := by
  have h (j : ℤ) : ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (j • T) (j • T + T) → P t :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      ((AddCircle.measurePreserving_mk T (j • T)).quasiMeasurePreserving.ae hp)
  filter_upwards [ae_all_iff.mpr h] with t ht
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ioc hT.out t 0
  exact ht j ⟨by linarith [hj.1],by linarith [hj.2]⟩

end LongTails.Proofs.BrightnessRotationClearance
