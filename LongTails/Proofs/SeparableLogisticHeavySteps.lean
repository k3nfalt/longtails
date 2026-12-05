import LongTails.Proofs.SeparableLogisticTrajectory

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHeavySteps

open SeparableLogisticTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

lemma total_eq (x : ι → E) (B : ℝ) (T : ℕ) :
    total x B T = ∑ t ∈ Finset.range T, ∑ i, weight x B t i := by
  induction T with
  | zero => simp [total, coeff]
  | succ T ih => rw [total_succ, Finset.sum_range_succ, ih]

lemma heavy_mass (x : ι → E) (B θ : ℝ) (T : ℕ) :
    ((Finset.range T).filter fun t => θ ≤ ∑ i, weight x B t i).card * θ ≤ total x B T := by
  rw [total_eq, ← nsmul_eq_mul, ← Finset.sum_const]
  apply (Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun t _ _ => Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _

lemma heavy_count (x : ι → E) (u : E) (B : ℝ) {γ m₀ θ : ℝ} (hγ : 0 < γ)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hm : 0 < m₀) (hB : 2 ≤ B * m₀) (hθ : 0 < θ) (T : ℕ)
    (hb : ∀ t < T, m₀ ≤ ∑ i, weight x B t i) :
    (((Finset.range T).filter fun t => θ ≤ ∑ i, weight x B t i).card : ℝ) ≤
      2 * (Fintype.card ι : ℝ) / (γ ^ 2 * θ) := by
  have h1 := heavy_mass x B θ T
  have h2 := total_bound x u B hγ hu hsep hx hm hB T hb
  rw [← div_div, le_div_iff₀ hθ]
  exact h1.trans h2

end LongTails.Proofs.SeparableLogisticHeavySteps
