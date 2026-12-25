import LongTails.TemplateLowerBound
import LongTails.Proofs.SaddleAveraging

namespace LongTails.Proofs.SaddleHardness

open LongTails.Setups.EnvelopeSaddle SaddleSimulation SaddleScaling SaddleAveraging
open FullGeneralizedSmoothZeroQuery OracleTemplate MeasureTheory Classical EnvelopeScale

noncomputable section

variable {p : Bounds}

lemma quadratic_bound (hp : Regular p) (z : Point p.toPublic) (L : ℝ) (hL : 0 ≤ L)
    (hgap : L / 2 * ‖z‖ ^ 2 ≤ p.Δ) :
    legal p (quadratic L z) (exactOracle p (quadratic L z)) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl⟩
  · unfold quadratic
    exact contDiff_const.mul ((show ContDiff ℝ 3 (fun x : Point p.toPublic => x - z) from
      contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
  · intro x
    have hg : gradient (quadratic L z) = fun y => L • (y - z) :=
      funext (fun y => (quadratic_gradient L z y).gradient)
    have hH : fderiv ℝ (fun y => L • (y - z)) =
        fun _ => L • ContinuousLinearMap.id ℝ (Point p.toPublic) := by
      funext y
      exact (((hasFDerivAt_id y).sub_const z).const_smul L).fderiv
    rw [hg, hH, (hasFDerivAt_const (𝕜 := ℝ) (L • ContinuousLinearMap.id ℝ (Point p.toPublic)) x).fderiv,
      ContinuousLinearMap.opNorm_zero]
    exact hp.nonneg.trans (hp.mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (norm_nonneg _) (norm_nonneg _))
  · intro x
    apply (sub_le_self _ (quadratic_nonneg L hL z x)).trans
    simpa only [quadratic, zero_sub, norm_neg] using hgap

lemma zero_failure (hp : Regular p) (hd : 0 < p.d) (A : Alg p) : failure p A 0 := by
  let r := p.Δ / (8 * p.ε)
  let L := 3 * p.ε / r
  let e : Point p.toPublic := EuclideanSpace.single ⟨0, hd⟩ 1
  let z (i : Fin 3) := ((i.val : ℝ) * r) • e
  have he : ‖e‖ = 1 := by simp [e]
  have hε := hp.grad
  have hΔ := hp.gap
  have hr : 0 < r := by unfold r; positivity
  have hL : 0 < L := by unfold L; positivity
  have hLr : L * r = 3 * p.ε := div_mul_cancel₀ _ hr.ne'
  have hΔr : r * (8 * p.ε) = p.Δ := div_mul_cancel₀ _ (by positivity)
  refine average (ι := Fin 3) (by simp) hp A 0 (fun i => quadratic L (z i)) ?_ ?_
  · intro i
    apply quadratic_bound hp _ _ hL.le
    have hz : ‖z i‖ ≤ 2 * r := by
      unfold z
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val ≤ 2 by omega)) hr.le
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity)).trans
    linarith [congrArg (fun a => a * r) hLr]
  intro seed ξ
  simp only [output_eq, Function.iterate_zero_apply]
  let x := A.output (A.initial seed)
  let S (i : Fin 3) := stationary p.toPublic (quadratic L (z i)) x
  have small (i : Fin 3) (hi : S i) : ‖x - z i‖ ≤ r / 3 := by
    have h := hi.1
    rw [(quadratic_gradient L (z i) x).gradient, field, norm_smul, Real.norm_of_nonneg hL.le] at h
    apply le_of_mul_le_mul_left _ hL
    linarith
  have sep (i j : Fin 3) (hij : i < j) : r ≤ ‖z j - z i‖ := by
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    unfold z
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right h hr.le]) (le_abs_self _)
  have excl (i j : Fin 3) (hi : S i) (hj : S j) (hij : i < j) : False := by
    have h := norm_sub_le (x - z i) (x - z j)
    rw [sub_sub_sub_cancel_left] at h
    linarith [sep i j hij, small i hi, small j hj]
  change 3 * (∑ i, if S i then (1 : ℝ) else 0) ≤ Fintype.card (Fin 3)
  by_cases h : ∃ i, S i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hi]
    intro j _ hji
    exact ite_eq_right (fun hj => (lt_or_gt_of_ne hji).elim (excl j i hj hi) (excl i j hi hj))
  push Not at h
  simp [h]

def sufficient (p : Bounds) : Prop :=
  Regular p ∧ (p.Δ * rate p) ^ 2 * (p.Δ * rate p + p.ε / level p) ^ 2 ≤ (p.d : ℝ)

lemma dimension_pos (hp : sufficient p) : 0 < p.d := by
  have hd : (p.Δ * rate p) ^ 2 * (p.Δ * rate p + p.ε / level p) ^ 2 ≤ (p.d : ℝ) := hp.2
  have ht := level_pos hp.1
  have hr := rate_pos hp.1
  have hε := hp.1.grad
  have hΔ := hp.1.gap
  have h : (0 : ℝ) < p.d := lt_of_lt_of_le (by positivity) hd
  exact_mod_cast h

set_option exponentiation.threshold 512 in
lemma below (hp : sufficient p) (A : Alg p) (b : ℕ)
    (hb : b ≤ ⌊p.Δ * rate p / 2 ^ 330⌋₊) : failure p A b := by
  have hd := dimension_pos hp
  by_cases hz : b = 0
  · subst b
    exact zero_failure hp.1 hd A
  let m := b + 1
  let T := p.Δ * rate p
  let Z := T + p.ε / level p
  have ht := level_pos hp.1
  have hr := rate_pos hp.1
  have hε := hp.1.grad
  have hΔ := hp.1.gap
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₂ : (b : ℝ) * 2 ^ 330 ≤ p.Δ * rate p :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 330)).mp
      ((Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity)))
  have hN : ((m + 1 : ℕ) : ℝ) ≤ T / 2 ^ 165 := by
    unfold m T
    push_cast
    linarith
  have hT : 1 ≤ T := by unfold T; linarith
  have hZ : T ≤ Z := le_add_of_nonneg_right (div_pos hε ht).le
  have hT₀ : 0 ≤ T := by linarith
  have hZ₀ := hT₀.trans hZ
  have hN' : ((m + 1 : ℕ) : ℝ) ≤ T := by linarith
  have hd' : T ^ 2 * Z ^ 2 ≤ (p.d : ℝ) := hp.2
  have hbase : T ≤ T ^ 2 * Z ^ 2 :=
    (le_self_pow₀ hT (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hT.trans hZ)))
  refine hidden_failure hp.1 A b (show b < m by omega) ((p.d : ℝ) / 2) (by positivity)
    (by linarith) ?_ ?_
  · have hR : radius p m ≤ 2 ^ 75 * Z := by unfold radius Z; linarith
    have hbZ : ((b + 1 : ℕ) : ℝ) ≤ T / 2 ^ 165 :=
      (Nat.cast_le.mpr (show b + 1 ≤ m + 1 by omega)).trans hN
    have hR₀ := radius_pos hp.1 m
    calc
      _ ≤ 3 * (T / 2 ^ 165) * (T / 2 ^ 165) * ((2 * (2 ^ 75 * Z)) ^ 2 / (1 / 2 ^ 85) ^ 2) := by
        gcongr
      _ = 3 / 256 * (T ^ 2 * Z ^ 2) := by ring
      _ ≤ _ := by linarith [mul_nonneg (sq_nonneg T) (sq_nonneg Z)]
  · unfold m
    push_cast
    linarith

end

end LongTails.Proofs.SaddleHardness
