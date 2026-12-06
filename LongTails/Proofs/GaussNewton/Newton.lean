import LongTails.Proofs.GaussNewton.Secular
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter
open scoped Topology
namespace GaussNewtonJMLR.Secular
noncomputable section
variable {ι : Type*} [Fintype ι] {a d : ι → ℝ}

def update (a d : ι → ℝ) (β x : ℝ) := x + (β - theta a d x) / slope a d x

theorem newton_bounds (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0)
    {x r : ℝ} (hx : 0 < x) (hxr : x ≤ r) :
    x ≤ update a d (theta a d r) x ∧ update a d (theta a d r) x ≤ r := by
  obtain ⟨hm, hc⟩ := increasing_concave hd ha
  have hr := hx.trans_le hxr
  have hp i := add_pos_of_nonneg_of_pos (hd i) hx
  have hs : 0 < slope a d x := div_pos (moment_pos hp ha 3)
    (pow_pos (Real.sqrt_pos.mpr (moment_pos hp ha 2)) _)
  unfold update
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hm.monotoneOn hx hr hxr)) hs.le)
  · obtain h | rfl := hxr.lt_or_eq
    · have ht := hc.slope_le_of_hasDerivAt hx hr h (theta_deriv hp ha)
      rw [slope_def_field] at ht
      have ht' := (div_le_iff₀ (sub_pos.mpr h)).mp ht
      have : (theta a d r - theta a d x) / slope a d x ≤ r - x := by
        apply (div_le_iff₀ hs).mpr
        linarith [mul_comm (slope a d x) (r-x)]
      linarith
    · simp

theorem newton_converges (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0)
    {u : ℕ → ℝ} {r β : ℝ} (hrβ : theta a d r = β) (h₀ : 0 < u 0) (h₁ : u 0 ≤ r)
    (step : ∀ n, u (n+1) = update a d β (u n)) :
    Monotone u ∧ Tendsto u atTop (𝓝 r) := by
  subst β
  have inv (n : ℕ) : u 0 ≤ u n ∧ u n ≤ r := by
    induction n with
    | zero => exact ⟨le_rfl, h₁⟩
    | succ n ih =>
      rw [step]
      obtain ⟨l, h⟩ := newton_bounds hd ha (h₀.trans_le ih.1) ih.2
      exact ⟨ih.1.trans l, h⟩
  have mono : Monotone u := monotone_nat_of_le_succ fun n ↦ by
    rw [step]
    exact (newton_bounds hd ha (h₀.trans_le (inv n).1) (inv n).2).1
  let z := ⨆ n, u n
  have hb : BddAbove (range u) := ⟨r, forall_mem_range.mpr fun n ↦ (inv n).2⟩
  have hz : 0 < z := h₀.trans_le (le_ciSup hb 0)
  have lim : Tendsto u atTop (𝓝 z) := tendsto_atTop_ciSup mono hb
  have hp i := add_pos_of_nonneg_of_pos (hd i) hz
  have hs : 0 < slope a d z := div_pos (moment_pos hp ha 3)
    (pow_pos (Real.sqrt_pos.mpr (moment_pos hp ha 2)) _)
  have cts : ContinuousAt (update a d (theta a d r)) z :=
    continuousAt_id.add ((continuousAt_const.sub (theta_deriv hp ha).continuousAt).div
      (slope_deriv hp ha).continuousAt hs.ne')
  have lim' : Tendsto (fun n ↦ u (n+1)) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mpr lim
  have lim'' : Tendsto (fun n ↦ u (n+1)) atTop (𝓝 (update a d (theta a d r) z)) := by
    simpa only [step, Function.comp_def] using (cts.tendsto.comp lim)
  have fixpt := tendsto_nhds_unique lim' lim''
  unfold update at fixpt
  have hzβ : theta a d r = theta a d z := by
    have hdiv : (theta a d r - theta a d z) / slope a d z = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hs.ne')
  have he := (increasing_concave hd ha).1.injOn (h₀.trans_le h₁) hz hzβ
  exact ⟨mono, he ▸ lim⟩

theorem newton_quadratic (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l r,
      r - update a d (theta a d r) x ≤ C * (r-x)^2 := by
  have positive {x} (hx : x ∈ Icc l r) (i : ι) := add_pos_of_nonneg_of_pos (hd i) (hl.trans_le hx.1)
  have cs : ContinuousOn (slope a d) (Icc l r) :=
    fun x hx ↦ (slope_deriv (positive hx) ha).continuousAt.continuousWithinAt
  have cc : ContinuousOn (fun x ↦ |curvature a d x|) (Icc l r) := by
    intro x hx
    have cm (k : ℕ) := (moment_deriv a d k (positive hx)).continuousAt
    have hp := moment_pos (positive hx) ha 2
    exact (((continuousAt_const.mul (((cm 3).pow 2).sub ((cm 2).mul (cm 4)))).div
      (((cm 2).sqrt).pow 5) (pow_ne_zero 5 (Real.sqrt_pos.mpr hp).ne')).abs).continuousWithinAt
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr) cs
  obtain ⟨w, hw, hwmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) cc
  have sv : 0 < slope a d v := div_pos (moment_pos (positive hv) ha 3)
    (pow_pos (Real.sqrt_pos.mpr (moment_pos (positive hv) ha 2)) _)
  let C := |curvature a d w| / slope a d v
  refine ⟨C, div_nonneg (abs_nonneg _) sv.le, ?_⟩
  intro x hx
  have sx : 0 < slope a d x := sv.trans_le (hvmin hx)
  obtain hxr | hxr := hx.2.lt_or_eq
  · have ix {z : ℝ} (hz : z ∈ Icc x r) : z ∈ Icc l r := ⟨hx.1.trans hz.1, hz.2⟩
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope (theta a d) (slope a d) hxr
      (fun z hz ↦ (theta_deriv (positive (ix hz)) ha).continuousAt.continuousWithinAt)
      (fun z hz ↦ theta_deriv (positive (ix (Ioo_subset_Icc_self hz))) ha)
    have ixy {z : ℝ} (hz : z ∈ Icc x y) : z ∈ Icc l r :=
      ⟨hx.1.trans hz.1, hz.2.trans hy.2.le⟩
    obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (slope a d) (curvature a d) hy.1
      (fun z hz ↦ cs _ (ixy hz) |>.mono (fun _ h ↦ ixy h))
      (fun z hz ↦ slope_deriv (positive (ixy (Ioo_subset_Icc_self hz))) ha)
    have h₁ := (eq_div_iff (sub_pos.mpr hxr).ne').mp hy'
    have h₂ := (eq_div_iff (sub_pos.mpr hy.1).ne').mp hz'
    have hc : - |curvature a d w| ≤ curvature a d z :=
      (abs_le.mp (hwmax (ixy (Ioo_subset_Icc_self hz)))).1
    have diff : slope a d x - slope a d y ≤ |curvature a d w| * (r-x) := by
      nlinarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hy.1.le),
        mul_nonneg (abs_nonneg (curvature a d w)) (sub_nonneg.mpr hy.2.le)]
    have scale : |curvature a d w| ≤ C * slope a d x := by
      change _ ≤ _ / _ * _
      calc
        _ = |curvature a d w| / slope a d v * slope a d v := (div_mul_cancel₀ _ sv.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hvmin hx) (div_nonneg (abs_nonneg _) sv.le)
    unfold update
    apply (mul_le_mul_iff_left₀ sx).mp
    field_simp [sx.ne']
    nlinarith [mul_le_mul_of_nonneg_right diff (sub_nonneg.mpr hxr.le),
      mul_le_mul_of_nonneg_right scale (sq_nonneg (r-x))]
  · subst x
    simp [update]

end
end GaussNewtonJMLR.Secular
