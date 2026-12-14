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
  let s := B*⟪point x B t,x i⟫
  rw [weight,Real.sigmoid_def,neg_neg] at ht
  have bound : θ*(1+Real.exp s) ≤ 1 := (le_div_iff₀ (show 0 < 1+Real.exp s by positivity)).mp
    (by simpa only [s,one_div] using ht)
  rw [le_div_iff₀ (mul_pos hB hθ)]
  have score : s ≤ 1+Real.exp s := by linarith only [Real.add_one_le_exp s]
  dsimp only [s] at *
  nlinarith only [bound,mul_le_mul_of_nonneg_left score hθ.le]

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

end LongTails.Proofs.SeparableLogisticTrajectory
