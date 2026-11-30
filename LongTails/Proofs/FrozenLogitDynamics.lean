import LongTails.Proofs.FrozenAxialShooting
import LongTails.Proofs.BrightnessOpeningLaw

open Filter
open scoped Topology

namespace LongTails.Proofs.FrozenLogitDynamics

open FrozenAxialShooting (iterate)
open BrightnessOpeningLaw (opening)

variable {n : ℕ+}

noncomputable def force (a m : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, a j * Real.sigmoid (-m j)

noncomputable def path (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (e h : ℝ) :
    ℕ → Fin n → ℝ
  | 0 => m
  | k+1 => fun i =>
    let s := path d m G e h k
    s i + h * (d i * force d s + e * force (G i) s)

lemma continuous_path (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (h : ℝ) (k : ℕ) :
    ∀ i, Continuous (fun e => path d m G e h k i) := by
  induction k with
  | zero => exact fun _ => continuous_const
  | succ k ih =>
    intro i
    dsimp only [path, force]
    fun_prop (disch := assumption)

lemma zero_path (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (h : ℝ) (k : ℕ) (i : Fin n) :
    path d m G 0 h k i = m i + d i * iterate (opening d m) 0 h k := by
  induction k generalizing i with
  | zero => simp [path, iterate]
  | succ k ih =>
    dsimp only [path,iterate,force,opening]
    simp only [ih,zero_mul,add_zero]
    simp_rw [add_comm (m _) (d _ * _)]
    ring

lemma axial_fit_persists (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (h : ℝ) (k : ℕ)
    (hs : ∀ i, 0 < m i + d i * iterate (opening d m) 0 h k) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, 0 < path d m G e h k i := by
  rw [Filter.eventually_all]
  intro i
  exact (continuous_path d m G h k i).continuousAt.eventually <|
    lt_mem_nhds (by simpa only [zero_path] using hs i)

lemma force_cap (a m : Fin n → ℝ) :
    force a m ≤ (n : ℝ)⁻¹ * ∑ j, max (a j) 0 := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  rcases le_total 0 (a j) with hp | hn
  · exact (mul_le_of_le_one_right hp (Real.sigmoid_lt_one _).le).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (Real.sigmoid_pos _).le).trans (le_max_right _ _)

lemma force_neg (a m : Fin n → ℝ) : force (-a) m = -force a m := by
  simp [force, Finset.sum_neg_distrib]


noncomputable def mass (a : Fin n → ℝ) := (n : ℝ)⁻¹ * ∑ j, max (a j) 0

lemma opening_zero (d m : Fin n → ℝ) : opening d m 0 = force d m := by
  simp [opening, force]

lemma opening_limit (d m : Fin n → ℝ) :
    Tendsto (opening d m) atTop (𝓝 (-mass (-d))) := by
  rw [mass, ← mul_neg, ← Finset.sum_neg_distrib]
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro i _
  rcases lt_trichotomy (d i) 0 with hn | hz | hp
  · have ht := tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ (m i) (tendsto_id.const_mul_atTop_of_neg hn))
    simpa [Pi.neg_apply, max_eq_left (neg_nonneg.mpr hn.le), Function.comp_def]
      using (Real.tendsto_sigmoid_atTop.comp ht).const_mul (d i)
  · simp [hz]
  · have ht := tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (m i) (tendsto_id.const_mul_atTop hp))
    simpa [Pi.neg_apply, max_eq_right (neg_nonpos.mpr hp.le), Function.comp_def]
      using (Real.tendsto_sigmoid_atBot.comp ht).const_mul (d i)

lemma wrong_way_bound (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) {e h : ℝ}
    (he : 0 ≤ e) (hh : 0 ≤ h) (i : Fin n) (hi : d i ≤ 0) (k : ℕ) :
    path d m G e h (k+1) i ≤ m i + h *
      (d i * (force d m - k * mass (-d)) + (k+1) * e * mass (G i)) := by
  induction k with
  | zero =>
    simp only [path, Nat.cast_zero, zero_mul, sub_zero, zero_add, one_mul]
    gcongr
    exact force_cap _ _
  | succ k ih =>
    let s := path d m G e h (k+1)
    have ha : -mass (-d) ≤ force d s := by
      have h' := force_cap (-d) s
      rw [force_neg] at h'
      exact neg_le.mp h'
    have hb : force (G i) s ≤ mass (G i) := force_cap _ _
    change s i + h * (d i * force d s + e * force (G i) s) ≤ _
    change s i ≤ _ at ih
    rw [Nat.cast_succ]
    nlinarith only [ih, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonpos_left ha hi) hh, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb he) hh]


lemma path_reflect (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (e h : ℝ) (k : ℕ) :
    path (-d) m G e h k = path d m G e h k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [path,ih,force_neg,Pi.neg_apply,neg_mul_neg]

lemma exact_left (d m : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (k : ℕ)
    (hp : ∀ j < k, 0 < force d m - j * mass (-d))
    (ht : force d m - k * mass (-d) < 0)
    (hi : ∃ i, m i ≤ 0) {y : ℝ} (hy : y < 0) (hf : ∀ i, 0 < m i + d i * y) :
    ∃ h > 0, ∀ᶠ e in 𝓝 (0 : ℝ), 0 ≤ e →
      (∀ i, 0 < path d m G e h (k+1) i) ∧
      ∀ j ≤ k, ∀ r > 0, ¬ ∀ i, 0 < path d m G e r j i := by
  have hc : Continuous (opening d m) := by unfold opening; fun_prop
  obtain ⟨h,hh,heq⟩ := FrozenAxialShooting.shoot_left hc (opening_limit d m) k
    (by simpa only [opening_zero] using hp) (by simpa only [opening_zero] using ht) hy
  obtain ⟨i,hm⟩ := hi
  have hd : d i < 0 := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hn hy.le, hf i]
  have early (j : Fin (k+1)) : ∀ᶠ e in 𝓝 (0 : ℝ), 0 ≤ e →
      ∀ r > 0, ¬ ∀ i, 0 < path d m G e r j i := by
    obtain ⟨j,hj⟩ := j
    cases j with
    | zero => exact .of_forall fun _ _ _ _ hall => hm.not_gt (hall i)
    | succ j =>
      have hj' : j < k := by omega
      have hn := mul_neg_of_neg_of_pos hd (hp j hj')
      have H : ∀ᶠ e in 𝓝 (0 : ℝ),
          d i * (force d m - j * mass (-d)) + (j+1) * e * mass (G i) < 0 := by
        have hc' : Continuous (fun e : ℝ =>
          d i * (force d m - j * mass (-d)) + (j+1) * e * mass (G i)) := by fun_prop
        exact hc'.continuousAt.eventually (gt_mem_nhds (by simpa using hn))
      filter_upwards [H] with e hneg he r hr hall
      have hb := wrong_way_bound d m G he hr.le i hd.le j
      exact (hall i).not_ge (hb.trans (add_nonpos hm (mul_nonpos_of_nonneg_of_nonpos hr.le hneg.le)))
  refine ⟨h,hh,?_⟩
  filter_upwards [axial_fit_persists d m G h (k+1) (by simpa only [heq] using hf),
    Filter.eventually_all.mpr early] with e hgood hbad he
  exact ⟨hgood,fun j hj => hbad ⟨j,Nat.lt_succ_of_le hj⟩ he⟩

end LongTails.Proofs.FrozenLogitDynamics
