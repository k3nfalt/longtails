import LongTails.Proofs.RelativeMonotoneOracle

noncomputable section

namespace LongTails.Proofs.RelativeMonotone

variable {N M : ℕ}

def exchange (i : Fin (N+1)) : Key N M × Fin M ≃ Key N M × Fin M where
  toFun a := (Function.update a.1 i a.2, a.1 i)
  invFun a := (Function.update a.1 i a.2, a.1 i)
  left_inv a := by simp
  right_inv a := by simp

lemma slot_sum (i : Fin (N+1)) (g : Key N M → Fin M → ℝ)
    (hg : ∀ s j, g (Function.update s i j) = g s) (hb : ∀ s, ∑ j, g s j ≤ 1) :
    (M : ℝ) * ∑ s, g s (s i) ≤ Fintype.card (Key N M) := by
  have h := (exchange (M := M) i).sum_comp (fun a => g a.1 a.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [exchange, Equiv.coe_fn_mk, hg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [h]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => hb s)

namespace Data

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  (d : Data E N) (J : Slots E N M →ₗᵢ[ℝ] D)

def exposure (i : Fin (N+1)) (x : D) (j : Fin M) : ℝ :=
  ‖pull J x i j‖ ^ 2 / (d.R + ‖x‖) ^ 2

lemma exposure_bound (i : Fin (N+1)) (x : D) :
    ∑ j, d.exposure J i x j ≤ 1 := by
  unfold exposure
  rw [← Finset.sum_div, ← PiLp.norm_sq_eq_of_L2]
  have hr := d.hR
  rw [div_le_iff₀ (by positivity), one_mul]
  have he := Finset.single_le_sum (f := fun k => ‖pull J x k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← PiLp.norm_sq_eq_of_L2] at he
  exact he.trans (by gcongr; linarith [pull_bound J x])

def cost (X : Key N M → Fin (N+1) → D) (s : Key N M) : ℝ :=
  ∑ k, ∑ i : Fin (N+1), if k ≤ i then d.exposure J i (X s k) (s i) else 0

lemma cost_good (X : Key N M → Fin (N+1) → D) (s : Key N M)
    (h : d.cost J X s ≤ d.β ^ 2) (k : Fin (N+1)) : d.safe J s k.val (X s k) := by
  intro i hi
  let a := fun k i : Fin (N+1) => if k ≤ i then d.exposure J i (X s k) (s i) else 0
  have ha (k i) : 0 ≤ a k i := by unfold a exposure; split <;> positivity
  have he : a k i ≤ d.β ^ 2 := by
    apply le_trans _ h
    exact (Finset.single_le_sum (f := a k) (fun j _ => ha k j) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l => ∑ j, a l j)
        (fun l _ => Finset.sum_nonneg fun j _ => ha l j) (Finset.mem_univ k))
  have hr := d.hR
  have hb := d.hβ
  unfold a exposure at he
  rw [ite_eq_left (show k ≤ i from hi), div_le_iff₀ (by positivity), ← mul_pow] at he
  exact (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ d.δ (X s k) by unfold δ; positivity)).mp he

lemma cost_sum (X : Key N M → Fin (N+1) → D)
    (hx : ∀ (s t : Key N M) (k : Fin (N+1)),
      (∀ i : Fin (N+1), i.val < k.val → s i = t i) → X s k = X t k) :
    (M : ℝ) * ∑ s, d.cost J X s ≤ ((N : ℝ)+1)^2 * Fintype.card (Key N M) := by
  unfold cost
  rw [Finset.sum_comm, Finset.mul_sum]
  have he : ∑ _k : Fin (N+1), ∑ _i : Fin (N+1), (Fintype.card (Key N M) : ℝ) =
      ((N : ℝ)+1)^2 * Fintype.card (Key N M) := by simp; ring
  rw [← he]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k ≤ i
  · simp only [ite_eq_left hi]
    apply slot_sum i (fun s => d.exposure J i (X s k)) _ (fun _ => d.exposure_bound J i _)
    intro s j
    rw [hx (Function.update s i j) s k]
    intro l hl
    exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le (show l < k from hl) hi)) _ _
  · simp [hi]

end Data
end LongTails.Proofs.RelativeMonotone
