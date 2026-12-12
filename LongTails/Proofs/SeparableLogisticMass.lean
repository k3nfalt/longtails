import LongTails.Proofs.SeparableLogisticComparator

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

lemma displacement_lower (x : ι → E) (c : ι → ℝ) {u : E} {γ : ℝ}
    (hu : ‖u‖ = 1) (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, γ ≤ ⟪u, x i⟫) :
    γ * ∑ i, c i ≤ ‖∑ i, c i • x i‖ := by
  calc
    γ * ∑ i, c i = ∑ i, c i * γ := by rw [Finset.mul_sum]; simp only [mul_comm]
    _ ≤ ∑ i, c i * ⟪u, x i⟫ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx i) (hc i)
    _ = ⟪u, ∑ i, c i • x i⟫ := by simp [inner_sum, real_inner_smul_right]
    _ ≤ _ := by simpa [hu] using real_inner_le_norm u (∑ i, c i • x i)

lemma weighted_end_score (x : ι → E) (c : ι → ℝ) (w u : E) {γ : ℝ}
    (hu : ‖u‖ = 1) (hγ : 0 ≤ γ) (hc : ∀ i, 0 ≤ c i)
    (hx : ∀ i, γ ≤ ⟪u, x i⟫) (hw : ∀ i, 0 ≤ ⟪w, x i⟫) :
    γ^2 * (∑ i, c i)^2 ≤ ∑ i, c i * ⟪w + ∑ j, c j • x j, x i⟫ := by
  let d := ∑ i, c i • x i
  have hd := displacement_lower x c hu hc hx
  have hw' : 0 ≤ ⟪w, d⟫ := by
    simp only [d, inner_sum, real_inner_smul_right]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hw i)
  calc
    _ = (γ * ∑ i, c i) ^ 2 := (mul_pow ..).symm
    _ ≤ ‖d‖ ^ 2 := by
      exact pow_le_pow_left₀ (mul_nonneg hγ (Finset.sum_nonneg fun i _ => hc i)) hd 2
    _ ≤ ⟪w + d, d⟫ := by rw [inner_add_left, real_inner_self_eq_norm_sq]; linarith
    _ = _ := by
      conv_lhs => arg 2; unfold d
      rw [inner_sum]; simp only [real_inner_smul_right]

lemma covering_mass [DecidableEq ι] (x : ι → E) (c : ι → ℝ) (w u : E) (A : Finset ι)
    {γ τ M H : ℝ} (hu : ‖u‖ = 1) (hγ : 0 ≤ γ) (hc : ∀ i, 0 ≤ c i)
    (hx : ∀ i, γ ≤ ⟪u, x i⟫) (hw : ∀ i, 0 ≤ ⟪w, x i⟫)
    (htouch : ∀ i ∈ A, ⟪w + ∑ j, c j • x j, x i⟫ ≤ τ + M)
    (hother : ∀ i ∉ A, ⟪w + ∑ j, c j • x j, x i⟫ ≤ H)
    (ht : 0 ≤ τ + M) :
    γ ^ 2 * (∑ i, c i) ^ 2 ≤ (τ + M) * (∑ i, c i) + H * ∑ i ∈ Aᶜ, c i := by
  classical
  let d := ∑ i, c i • x i
  have hA := Finset.sum_le_sum (s := A) fun i hi =>
    mul_le_mul_of_nonneg_left (htouch i hi) (hc i)
  have hC := Finset.sum_le_sum (s := Aᶜ) fun i hi =>
    mul_le_mul_of_nonneg_left (hother i (Finset.mem_compl.mp hi)) (hc i)
  have hS : ∑ i ∈ A, c i ≤ ∑ i, c i :=
    Finset.sum_le_univ_sum_of_nonneg fun i => hc i
  calc
    _ ≤ ∑ i, c i * ⟪w + d, x i⟫ := weighted_end_score x c w u hu hγ hc hx hw
    _ ≤ (∑ i ∈ A, c i) * (τ + M) + (∑ i ∈ Aᶜ, c i) * H := by
      rw [← Finset.sum_add_sum_compl A, Finset.sum_mul, Finset.sum_mul]
      exact add_le_add hA hC
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hS ht]

lemma logistic_work (s : ℝ) : s * Real.sigmoid (-s) ≤ 1 := by
  rw [Real.sigmoid_def, neg_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith [Real.add_one_le_exp s]


lemma update_energy_factor (x : ι → E) (w : E) {B m₀ c : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hm : 0 < m₀) (hBp : 0 < B) (hc : 0 ≤ c) (hB : 2 ≤ c*(B*m₀))
    (hmass : m₀ ≤ ∑ i, Real.sigmoid (-(B * ⟪w, x i⟫))) :
    let q := fun i => Real.sigmoid (-(B * ⟪w, x i⟫))
    ‖w + ∑ i, q i • x i‖ ^ 2 ≤
      ‖w‖ ^ 2 + (1+c) * (Fintype.card ι : ℝ) * ∑ i, q i := by
  let q := fun i => Real.sigmoid (-(B * ⟪w, x i⟫))
  let d := ∑ i, q i • x i
  let m := ∑ i, q i
  have hqp (i : ι) : 0 ≤ q i := Real.sigmoid_nonneg _
  have hmp : 0 ≤ m := hm.le.trans hmass
  have hcard : m ≤ (Fintype.card ι : ℝ) := by
    simpa [m] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Real.sigmoid_le_one (-(B * ⟪w, x i⟫))
  have hnd : ‖d‖ ≤ m := by
    calc
      _ ≤ ∑ i, ‖q i • x i‖ := norm_sum_le _ _
      _ ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hqp i)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (hqp i)
  have hi : B * ⟪w, d⟫ ≤ (Fintype.card ι : ℝ) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => logistic_work (B * ⟪w, x i⟫)
    simpa [d, inner_sum, real_inner_smul_right, Finset.mul_sum, q, mul_comm,
      mul_left_comm, mul_assoc] using hh
  have hwork : 2 * ⟪w, d⟫ ≤ c*(Fintype.card ι : ℝ) * m := by
    apply (mul_le_mul_iff_right₀ hBp).mp
    calc
      _ = 2 * (B * ⟪w, d⟫) := by ring
      _ ≤ 2 * (Fintype.card ι : ℝ) := by linarith
      _ ≤ _ := by
        have hb := hB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hBp.le) hc)
        nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))]
  change ‖w + d‖ ^ 2 ≤ ‖w‖ ^ 2 + (1+c) * _ * m
  rw [norm_add_sq_real]
  nlinarith [mul_le_mul_of_nonneg_right hcard hmp,
    pow_le_pow_left₀ (norm_nonneg d) hnd 2]

lemma update_energy (x : ι → E) (w : E) {B m₀ : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hm : 0 < m₀) (hB : 2 ≤ B * m₀)
    (hmass : m₀ ≤ ∑ i, Real.sigmoid (-(B * ⟪w, x i⟫))) :
    let q := fun i => Real.sigmoid (-(B * ⟪w, x i⟫))
    ‖w + ∑ i, q i • x i‖ ^ 2 ≤
      ‖w‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * ∑ i, q i := by
  have hBp : 0 < B := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hm.le]
  simpa only [one_add_one_eq_two] using update_energy_factor (c := 1) x w hx hm hBp
    zero_le_one (by simpa only [one_mul] using hB) hmass

end LongTails.Proofs.SeparableLogisticMass
