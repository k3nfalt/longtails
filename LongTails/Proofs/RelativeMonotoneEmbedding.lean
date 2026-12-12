import LongTails.Proofs.RelativeMonotoneLayers

noncomputable section

open scoped RealInnerProductSpace
open Module

namespace LongTails.Proofs.RelativeMonotone

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {N M : ℕ}

def inclusion (h : finrank ℝ E ≤ finrank ℝ D) : E →ₗᵢ[ℝ] D := by
  classical
  let b := stdOrthonormalBasis ℝ D
  let v := b.orthonormal.comp (Fin.castLE h) (Fin.castLE_injective h)
  let a := OrthonormalBasis.span v Finset.univ
  let e := (stdOrthonormalBasis ℝ E).equiv a
    ⟨fun i => ⟨i, Finset.mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact Submodule.subtypeₗᵢ _ |>.comp e.toLinearIsometry

abbrev Slots (E : Type) (N M : ℕ) :=
  PiLp 2 (fun _ : Fin (N+1) => PiLp 2 (fun _ : Fin M => E))

abbrev Key (N M : ℕ) := Fin (N+1) → Fin M

namespace Flag

variable (f : Flag E N)

def encode (s : Key N M) : E →ₗᵢ[ℝ] Slots E N M where
  toFun x := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => if s i = j then f.layer i x else 0
  map_add' x y := by ext i j; simp; split <;> simp
  map_smul' a x := by ext i j; simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, apply_ite, f.layer_energy]

def decode (s : Key N M) (y : Slots E N M) : E :=
  ∑ i, f.layer i (y i (s i))

lemma dual (s : Key N M) (x : E) (y : Slots E N M) :
    ⟪f.encode s x, y⟫ = ⟪x, f.decode s y⟫ := by
  rw [decode, inner_sum]
  simp only [encode, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (s i)]
  · simp [layer_inner]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma invert (s : Key N M) (x : E) : f.decode s (f.encode s x) = x := by
  simp [decode, encode, layer_self, layer_sum]

lemma contraction (s : Key N M) (y : Slots E N M) :
    ‖f.decode s y‖ ≤ ‖y‖ := by
  have h := real_inner_le_norm (f.encode s (f.decode s y)) y
  rw [dual, real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at h
  nlinarith [norm_nonneg y]

lemma encode_prefix (s t : Key N M) (k : ℕ) (he : ∀ i : Fin (N+1), i.val < k → s i = t i)
    {x : E} (hx : x ∈ f.K k) : f.encode s x = f.encode t x := by
  ext i j
  by_cases hi : i.val < k
  · simp [encode, he i hi]
  · simp [encode, f.layer_kill i (f.mono (le_of_not_gt hi) hx)]

def masked (s : Key N M) (y : Slots E N M) (δ : ℝ) (k : ℕ) : E :=
  ∑ i, if i.val < k ∧ δ < ‖y i (s i)‖ then f.layer i (y i (s i)) else 0

lemma masked_mem (s : Key N M) (y : Slots E N M) (δ : ℝ) (k : ℕ) :
    f.masked s y δ k ∈ f.K k := by
  apply Submodule.sum_mem
  intro i _
  split
  · rename_i h
    exact f.mono h.1 (f.layer_mem i _)
  · exact Submodule.zero_mem _

lemma masked_prefix (s t : Key N M) (y : Slots E N M) (δ : ℝ) (k : ℕ)
    (he : ∀ i : Fin (N+1), i.val < k → s i = t i) :
    f.masked s y δ k = f.masked t y δ k := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · rw [he i hi]
  · simp [hi]

def Small (s : Key N M) (y : Slots E N M) (δ : ℝ) (k : ℕ) : Prop :=
  ∀ i : Fin (N+1), k ≤ i.val → ‖y i (s i)‖ ≤ δ

lemma masked_eq (s : Key N M) (y : Slots E N M) (δ : ℝ) {k : ℕ} (h : Small s y δ k) :
    f.masked s y δ k = f.masked s y δ (N+1) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · simp [hi, i.isLt]
  · simp [hi, not_lt.mpr (h i (le_of_not_gt hi))]

lemma masked_close (s : Key N M) (y : Slots E N M) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖f.decode s y - f.masked s y δ (N+1)‖ ≤ ((N : ℝ)+1) * δ := by
  rw [decode, masked, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have h : ∑ _i : Fin (N+1), δ = ((N : ℝ)+1) * δ := by simp
  apply le_trans _ h.le
  apply Finset.sum_le_sum
  intro i _
  split
  · simpa using hδ
  · rename_i hi
    rw [sub_zero]
    exact (f.layer_bound i _).trans (le_of_not_gt fun h => hi ⟨i.isLt, h⟩)

end Flag

def pull (J : E →ₗᵢ[ℝ] D) : D →ₗ[ℝ] E := LinearMap.adjoint J.toLinearMap

lemma pull_inner (J : E →ₗᵢ[ℝ] D) (x : E) (y : D) :
    ⟪J x, y⟫ = ⟪x, pull J y⟫ := (LinearMap.adjoint_inner_right J.toLinearMap x y).symm

lemma pull_invert (J : E →ₗᵢ[ℝ] D) (x : E) : pull J (J x) = x := by
  apply ext_inner_left ℝ
  intro y
  rw [← pull_inner, J.inner_map_map]

lemma pull_bound (J : E →ₗᵢ[ℝ] D) (y : D) : ‖pull J y‖ ≤ ‖y‖ := by
  have h := real_inner_le_norm (J (pull J y)) y
  rw [pull_inner, real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at h
  nlinarith [norm_nonneg y]

lemma Flag.decode_eq (f : Flag E N) (s : Key N M) (J : Slots E N M →ₗᵢ[ℝ] D) (x : D) :
    f.decode s (pull J x) = pull (J.comp (f.encode s)) x := by
  apply ext_inner_left ℝ
  intro y
  rw [← f.dual, ← pull_inner, ← pull_inner]
  rfl

end LongTails.Proofs.RelativeMonotone
