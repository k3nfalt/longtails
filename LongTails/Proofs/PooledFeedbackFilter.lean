import LongTails.Algorithms.PooledErrorFeedback
import LongTails.Proofs.MixedNoiseGeometry
import LongTails.Proofs.Execution

open OracleTemplate
open LongTails.Setups.PooledErrorFeedback LongTails.Algorithms.PooledErrorFeedback

namespace LongTails.Proofs.PooledFeedback

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma endpoint_affine {m : ℕ} (hm : 0 < m) (u g : E) (r S : ℕ → E)
    (hs : ∀ i < 2 * m, S i = u + ((i : ℝ) + 1) • g - r i) :
    endpoint m S = u + (2 * (m : ℝ)) • g - endpoint m r := by
  let v := u + (2 * (m : ℝ)) • g
  have h (i : ℕ) (hi : i ∈ Finset.range m) :
      (2 : ℝ) • S (m + i) - S (2 * i + 1) =
        v - ((2 : ℝ) • r (m + i) - r (2 * i + 1)) := by
    have := Finset.mem_range.mp hi
    rw [hs _ (by omega), hs _ (by omega)]
    push_cast
    dsimp [v]
    module
  unfold endpoint
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0)]

omit [InnerProductSpace ℝ E] in
lemma subsum (r : ℕ → E) (m : ℕ) (j : ℕ → ℕ)
    (hi : Function.Injective j) (hb : ∀ i < m, j i < 2 * m) :
    ∑ i ∈ Finset.range m, ‖r (j i)‖ ^ 2 ≤ ∑ i ∈ Finset.range (2 * m), ‖r i‖ ^ 2 := by
  apply Finset.sum_le_sum_of_injOn j
  · exact hi.injOn
  · intro t ht
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (hb i (Finset.mem_range.mp hi'))
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => sq_nonneg _

lemma endpoint_energy {m : ℕ} (hm : 0 < m) (r : ℕ → E) :
    (m : ℝ) * ‖endpoint m r‖ ^ 2 ≤ 10 * ∑ i ∈ Finset.range (2 * m), ‖r i‖ ^ 2 := by
  let v := fun i => (2 : ℝ) • r (m+i) - r (2*i+1)
  have hb (i : ℕ) : ‖v i‖ ^ 2 ≤ 8 * ‖r (m+i)‖ ^ 2 + 2 * ‖r (2*i+1)‖ ^ 2 := by
    have h := norm_sub_le ((2 : ℝ) • r (m+i)) (r (2*i+1))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
      nlinarith [sq_nonneg (2 * ‖r (m+i)‖ - ‖r (2*i+1)‖)])
  have h := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hb i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hc := MixedNoise.norm_sum_sq_le (Finset.range m) v
  rw [Finset.card_range] at hc
  change (m : ℝ) * ‖(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, v i‖ ^ 2 ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹)]
  calc
    _ = ‖∑ i ∈ Finset.range m, v i‖ ^ 2 / (m : ℝ) := by field_simp
    _ ≤ ∑ i ∈ Finset.range m, ‖v i‖ ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      have h₁ := subsum r m (fun i => m+i)
        (by intro i j hij; dsimp only at hij; omega) (by intro i hi; omega)
      have h₂ := subsum r m (fun i => 2*i+1)
        (by intro i j hij; dsimp only at hij; omega) (by intro i hi; omega)
      linarith

omit [InnerProductSpace ℝ E] in
def step (g : E → E) (r : List E → E) (A : Algorithm E E E)
    (w : A.State × List E) : A.State × List E :=
  let x := (A.query w.1).2
  (A.update w.1 (g x + r w.2 - r (x :: w.2)), x :: w.2)

omit [InnerProductSpace ℝ E] in
lemma execute_device (g : E → E) (r : List E → E) (A : Algorithm E E E)
    (n : ℕ) (s : A.Seed) (ξ : (k : ℕ) → (device g r).Seed k) :
    execute (device g r) A (fun _ => n) s ξ =
      A.output (((step g r A)^[n] (A.initial s, [])).1) := by
  let T := fun w : A.State × List ((Fin 1 × E) × E) =>
    let q := A.query w.1
    let v := (device g r).answer w.2 q (ξ w.2.length)
    (A.update w.1 v, w.2 ++ [(q, v)])
  let F := fun w : A.State × List ((Fin 1 × E) × E) =>
    (w.1, (w.2.map (fun t => t.1.2)).reverse)
  have h : Function.Semiconj F T (step g r A) := by
    intro w
    simp [F, T, step, device]
  rw [execute_indexed]
  exact congrArg (fun w => A.output w.1) (h.iterate_right n (A.initial s, []))

end LongTails.Proofs.PooledFeedback
