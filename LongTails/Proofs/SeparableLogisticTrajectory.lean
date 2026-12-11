import LongTails.Proofs.SeparableLogisticMass

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticMass

namespace LongTails.Proofs.SeparableLogisticTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

noncomputable def point (x : ι → E) (B : ℝ) : ℕ → E
  | 0 => 0
  | t + 1 =>
    let w := point x B t
    w + ∑ i, Real.sigmoid (-(B * ⟪w, x i⟫)) • x i

noncomputable def weight (x : ι → E) (B : ℝ) (t : ℕ) (i : ι) : ℝ :=
  Real.sigmoid (-(B * ⟪point x B t, x i⟫))

noncomputable def coeff (x : ι → E) (B : ℝ) (t : ℕ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.range t, weight x B j i

noncomputable def total (x : ι → E) (B : ℝ) (t : ℕ) : ℝ := ∑ i, coeff x B t i

lemma point_eq (x : ι → E) (B : ℝ) (t : ℕ) :
    point x B t = ∑ i, coeff x B t i • x i := by
  induction t with
  | zero => simp [point, coeff]
  | succ t ih =>
    change point x B t + ∑ i, weight x B t i • x i = _
    conv_lhs => lhs; rw [ih]
    simp [coeff, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib]

lemma coeff_mono (x : ι → E) (B : ℝ) (i : ι) : Monotone fun t => coeff x B t i := by
  apply monotone_nat_of_le_succ
  intro t
  simp [coeff, Finset.sum_range_succ, weight, Real.sigmoid_nonneg]

lemma total_succ (x : ι → E) (B : ℝ) (t : ℕ) :
    total x B (t + 1) = total x B t + ∑ i, weight x B t i := by
  simp [total, coeff, Finset.sum_range_succ, Finset.sum_add_distrib]

lemma total_mono (x : ι → E) (B : ℝ) : Monotone (total x B) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => coeff_mono x B i h

lemma coeff_nonneg (x : ι → E) (B : ℝ) (t : ℕ) (i : ι) : 0 ≤ coeff x B t i :=
  Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _

lemma norm_diff_le (x : ι → E) (B : ℝ) (hx : ∀ i, ‖x i‖ ≤ 1) {s t : ℕ} (hst : s ≤ t) :
    ‖point x B t - point x B s‖ ≤ total x B t - total x B s := by
  rw [point_eq x B t, point_eq x B s, ← Finset.sum_sub_distrib]
  unfold total
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h := sub_nonneg.mpr (coeff_mono x B i hst)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) h

lemma total_bound_factor (x : ι → E) (u : E) (B : ℝ) {γ m₀ c : ℝ} (hγ : 0 < γ)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hm : 0 < m₀) (hBp : 0 < B) (hc : 0 ≤ c) (hB : 2 ≤ c*(B*m₀)) (T : ℕ)
    (hb : ∀ t < T, m₀ ≤ ∑ i, weight x B t i) :
    total x B T ≤ (1+c) * (Fintype.card ι : ℝ) / γ ^ 2 := by
  have hen (t : ℕ) (ht : t ≤ T) : ‖point x B t‖ ^ 2 ≤ (1+c) * (Fintype.card ι : ℝ) * total x B t := by
    induction t with
    | zero => simp [point, total, coeff]
    | succ t ih =>
      have hh := update_energy_factor x (point x B t) hx hm hBp hc hB (hb t (by omega))
      change ‖point x B (t + 1)‖ ^ 2 ≤ ‖point x B t‖ ^ 2 +
        (1+c) * (Fintype.card ι : ℝ) * ∑ i, weight x B t i at hh
      rw [total_succ]
      linarith [ih (by omega)]
  have hdisp := displacement_lower x (coeff x B T) hu (coeff_nonneg x B T) hsep
  rw [← point_eq] at hdisp
  have hS : 0 ≤ total x B T := Finset.sum_nonneg fun i _ => coeff_nonneg x B T i
  have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le hS) hdisp 2
  rw [mul_pow] at hsq
  have hh := hsq.trans (hen T le_rfl)
  rw [le_div_iff₀ (sq_pos_of_pos hγ)]
  by_cases hz : total x B T = 0
  · simp only [hz,zero_mul]; positivity
  · have hp := lt_of_le_of_ne hS (Ne.symm hz)
    nlinarith only [hh, mul_pos hp (show 0 < γ ^ 2 by positivity)]

lemma total_bound (x : ι → E) (u : E) (B : ℝ) {γ m₀ : ℝ} (hγ : 0 < γ)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hm : 0 < m₀) (hB : 2 ≤ B * m₀) (T : ℕ)
    (hb : ∀ t < T, m₀ ≤ ∑ i, weight x B t i) :
    total x B T ≤ 2 * (Fintype.card ι : ℝ) / γ ^ 2 := by
  have hBp : 0 < B := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hm.le]
  simpa only [one_add_one_eq_two] using total_bound_factor (c := 1) x u B hγ hu hsep hx hm
    hBp zero_le_one (by simpa only [one_mul] using hB) T hb

private lemma loss_le_twice_sigmoid {s : ℝ} (h : Real.sigmoid (-s) < 1/2) :
    Real.log (1 + Real.exp (-s)) ≤ 2 * Real.sigmoid (-s) := by
  have hc : 1 ≤ 2 * Real.sigmoid s := by rw [Real.sigmoid_neg] at h; linarith
  rw [← Real.sigmoid_mul_rexp_neg s, ← mul_assoc]
  calc
    _ ≤ Real.exp (-s) := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-s) by positivity)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hc

lemma mass_of_failure (x : ι → E) (B ε : ℝ) (t : ℕ)
    (hfail : (Fintype.card ι : ℝ) * ε <
      ∑ i, Real.log (1 + Real.exp (-(B * ⟪point x B t, x i⟫)))) :
    min (1 / 2) ((Fintype.card ι : ℝ) * ε / 2) ≤ ∑ i, weight x B t i := by
  by_contra h
  have hsmall := lt_of_not_ge h
  have hrow (i : ι) : weight x B t i < 1/2 :=
    (Finset.single_le_sum (f := weight x B t) (fun j _ => Real.sigmoid_nonneg _)
      (Finset.mem_univ i)).trans_lt (hsmall.trans_le (min_le_left _ _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    loss_le_twice_sigmoid (s := B * ⟪point x B t, x i⟫) (hrow i)
  change _ ≤ ∑ i, 2 * weight x B t i at hsum
  rw [← Finset.mul_sum] at hsum
  linarith only [hfail, hsum, hsmall.trans_le (min_le_right _ _)]

lemma point_interval (x : ι → E) (B : ℝ) (s t : ℕ) :
    point x B s + ∑ i, (coeff x B t i - coeff x B s i) • x i = point x B t := by
  rw [point_eq x B s, point_eq x B t]
  simp only [sub_smul, Finset.sum_sub_distrib]; abel

lemma margin_move (x : ι → E) (B : ℝ) (hx : ∀ i, ‖x i‖ ≤ 1)
    {s t : ℕ} (hst : s ≤ t) (i : ι) :
    |⟪point x B t, x i⟫ - ⟪point x B s, x i⟫| ≤ total x B t - total x B s := by
  rw [← inner_sub_left]
  calc
    _ ≤ ‖point x B t - point x B s‖ * ‖x i‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖point x B t - point x B s‖ * 1 := by gcongr; exact hx i
    _ ≤ _ := by simpa using norm_diff_le x B hx hst

lemma margin_touched (x : ι → E) {B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ) (t : ℕ) (i : ι)
    (ht : θ ≤ weight x B t i) : ⟪point x B t, x i⟫ ≤ 1 / (B * θ) := by
  rw [le_div_iff₀ (mul_pos hB hθ)]
  by_cases h : 0 ≤ ⟪point x B t, x i⟫
  · have hw := logistic_work (B * ⟪point x B t, x i⟫)
    change _ * weight x B t i ≤ 1 at hw
    nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hB.le h)]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (mul_pos hB hθ).le) zero_le_one

lemma coeff_interval_le (x : ι → E) (B θ : ℝ) (s t : ℕ) (hst : s ≤ t) (i : ι)
    (h : ∀ k, s ≤ k → k < t → weight x B k i ≤ θ) :
    coeff x B t i - coeff x B s i ≤ ((t - s : ℕ) : ℝ) * θ := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have hprev := ih (fun k hk hkt => h k hk (by omega))
    have hnext := h t hst (Nat.lt_succ_self t)
    have he : coeff x B (t + 1) i = coeff x B t i + weight x B t i := by
      simp only [coeff, Finset.sum_range_succ]
    rw [he, Nat.succ_sub hst, Nat.cast_succ]
    linarith

lemma total_duration (x : ι → E) (B m₀ : ℝ) (T : ℕ)
    (hb : ∀ t < T, m₀ ≤ ∑ i, weight x B t i) :
    (T : ℝ) * m₀ ≤ total x B T := by
  induction T with
  | zero => simp [total, coeff]
  | succ T ih =>
    have h := ih fun t ht => hb t (by omega)
    rw [total_succ, Nat.cast_succ]
    linarith [hb T (Nat.lt_succ_self T)]

end LongTails.Proofs.SeparableLogisticTrajectory
