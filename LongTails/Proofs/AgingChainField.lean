import LongTails.Proofs.AgingChainPenalty
import LongTails.Proofs.AgingChainSeq

open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainField

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine LongTails.Proofs.AgingChainUpper
open LongTails.Proofs.AgingChainHeavy LongTails.Proofs.AgingChainSpread
open LongTails.Proofs.AgingChainSeq LongTails.Proofs.AgingChainFunction
open LongTails.Proofs.AgingChainPenalty
open LongTails.Proofs.EllSmoothChain (Chain trunc trunc_apply)

variable {n : ℕ}

noncomputable def fC (u : Chain n) : ℝ := softC u + pen u

noncomputable def fgrad (u : Chain n) : Chain n := gradient softC u + pgrad u

lemma fC_hasGradientAt (u : Chain n) : HasGradientAt fC (fgrad u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((softC_diff u).hasGradientAt.hasFDerivAt).add (pen_hasGradientAt u).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp [fgrad]

lemma ext_single (i : Fin (n + 1)) :
    ext (EuclideanSpace.single i (1 : ℝ) : Chain n) = delta i.val := by
  funext j
  unfold delta
  by_cases h : j < n + 1
  · rw [ext_of_lt _ h]
    by_cases hji : j = i.val
    · rw [ifPos hji]
      have : (⟨j, h⟩ : Fin (n + 1)) = i := Fin.ext hji
      rw [this]
      simp
    · rw [ifNeg hji]
      have : (⟨j, h⟩ : Fin (n + 1)) ≠ i := fun hc => hji (by rw [← hc])
      simp [this]
  · rw [ext_of_ge _ (by omega)]
    have : j ≠ i.val := fun hc => h (by rw [hc]; exact i.isLt)
    rw [ifNeg this]

lemma grad_comp (u : Chain n) (i : Fin (n + 1)) :
    gradient softC u i = dsoft (n + 1) (ext u) (delta i.val) := by
  have h := inner_grad u (EuclideanSpace.single i (1 : ℝ))
  rw [ext_single] at h
  rw [← h, EuclideanSpace.inner_single_right]
  simp

lemma grad_comp_le (u : Chain n) (i : Fin (n + 1)) :
    gradient softC u i ≤ -Gi (n + 1) (ext u) i.val := by
  rw [grad_comp]; exact dsoft_delta_le _ _ _

lemma fgrad_apply (u : Chain n) (i : Fin (n + 1)) :
    fgrad u i = gradient softC u i + pgrad u i := rfl

lemma fgrad_sq_ge_G (u : Chain n) :
    ∑ i ∈ Finset.range (n + 1), Gi (n + 1) (ext u) i ^ 2 ≤ ‖fgrad u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Fin.sum_univ_eq_sum_range (fun i => Gi (n + 1) (ext u) i ^ 2) (n + 1)]
  apply Finset.sum_le_sum
  intro i _
  have h1 := grad_comp_le u i
  have h2 := pgrad_nonpos u i
  have h3 := Gi_nonneg (n + 1) (ext u) i.val
  rw [fgrad_apply]
  nlinarith

lemma fgrad_sq_ge_pen (u : Chain n) : ‖pgrad u‖ ^ 2 ≤ ‖fgrad u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have h1 := grad_comp_le u i
  have h2 := pgrad_nonpos u i
  have h3 := Gi_nonneg (n + 1) (ext u) i.val
  rw [fgrad_apply]
  nlinarith

noncomputable def gsq (N : ℕ) : ℝ :=
  min (1 / 2) (min (1 / (256 * (X0q N : ℝ) ^ 2)) (7 / (4 * (Jn N : ℝ) ^ 2)) / SS N)

theorem fgrad_lower (u : Chain n) (hu : u (Fin.last n) < 1 / 4) :
    gsq (n + 1) ≤ ‖fgrad u‖ ^ 2 := by
  unfold gsq
  by_cases h : ∃ i : Fin (n + 1), u i ≤ -(1 / 64)
  · obtain ⟨i, hi⟩ := h
    exact (min_le_left _ _).trans ((pgrad_norm_ge u hi).trans (fgrad_sq_ge_pen u))
  · push Not at h
    refine (min_le_right _ _).trans (le_trans ?_ (fgrad_sq_ge_G u))
    apply spread (n + 1) (ext u)
    · intro i hi
      have := h ⟨i, hi⟩
      rw [← ext_apply u ⟨i, hi⟩] at this
      exact this.le
    · omega
    · have e : ext u (n + 1 - 1) = u (Fin.last n) := by
        have := ext_apply u (Fin.last n)
        simpa using this
      rw [e]; exact hu

lemma fC_ge (u : Chain n) : -(9 * ((n : ℝ) + 1)) ≤ fC u := by
  unfold fC
  linarith [softC_ge u, pen_nonneg u]

lemma fC_le (u : Chain n) : fC u ≤ ‖u‖ := by
  unfold fC
  linarith [softC_nonpos u, pen_le u]

lemma fgrad_radial (u : Chain n) : -(8 * (35 + ((n : ℝ) + 1))) ≤ ⟪fgrad u, u⟫ := by
  unfold fgrad
  rw [inner_add_left, inner_grad]
  have h1 := dsoft_self_ge (n + 1) (ext u)
  have h2 := pgrad_radial u
  push_cast at h1
  linarith

section bounds

variable (Γ : ℝ) (hΓ0 : 0 ≤ Γ) (hΓ : (16 / 5) ^ 2 * SS (n + 1) ≤ Γ ^ 2)

include hΓ0 hΓ in
lemma fgrad_norm_le (u : Chain n) : ‖fgrad u‖ ≤ 8 * (140 + Γ) + 1 := by
  unfold fgrad
  exact (norm_add_le _ _).trans (add_le_add (grad_norm_le Γ hΓ0 hΓ u) (pgrad_norm_le u))

include hΓ0 hΓ in
lemma fgrad_lipschitz (u u' : Chain n) :
    ‖fgrad u - fgrad u'‖ ≤
      (48 * (4449 + 280 * Γ + Γ ^ 2 + (140 + Γ) ^ 2) + 256) * ‖u - u'‖ := by
  unfold fgrad
  have e : gradient softC u + pgrad u - (gradient softC u' + pgrad u') =
      (gradient softC u - gradient softC u') + (pgrad u - pgrad u') := by abel
  rw [e]
  have h1 := grad_lipschitz Γ hΓ0 hΓ u u'
  have h2 := pgrad_lipschitz u u'
  calc _ ≤ ‖gradient softC u - gradient softC u'‖ + ‖pgrad u - pgrad u'‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end bounds

section truncation

variable (m : ℕ) (u : Chain n) (hs : ∀ i : Fin (n + 1), m ≤ i.val → |u i| ≤ 1 / 128)

lemma ext_trunc_agree (i : ℕ) (hi : i ≤ m) : ext (trunc (m + 1) u) i = ext u i := by
  by_cases h : i < n + 1
  · rw [ext_of_lt _ h, ext_of_lt _ h, trunc_apply, ifPos (by simp; omega)]
  · rw [ext_of_ge _ (by omega), ext_of_ge _ (by omega)]

include hs in
lemma ext_small (i : ℕ) (hi : m ≤ i) : ext u i ≤ 1 / 8 := by
  by_cases h : i < n + 1
  · rw [ext_of_lt _ h]
    have := hs ⟨i, h⟩ hi
    have := le_abs_self (u ⟨i, h⟩)
    linarith
  · rw [ext_of_ge _ (by omega)]; norm_num

include hs in
lemma ext_trunc_small (i : ℕ) (hi : m ≤ i) : ext (trunc (m + 1) u) i ≤ 1 / 8 := by
  by_cases h : i < n + 1
  · rw [ext_of_lt _ h, trunc_apply]
    split_ifs
    · have := hs ⟨i, h⟩ hi
      have := le_abs_self (u ⟨i, h⟩)
      linarith
    · norm_num
  · rw [ext_of_ge _ (by omega)]; norm_num

include hs in
lemma softC_trunc : softC (trunc (m + 1) u) = softC u := by
  unfold softC
  exact soft_agree _ _ m (ext_trunc_agree m u) (ext_trunc_small m u hs) (ext_small m u hs) _

include hs in
lemma grad_trunc : gradient softC (trunc (m + 1) u) = gradient softC u := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_grad, inner_grad]
  exact dsoft_agree _ _ m (ext_trunc_agree m u) (ext_trunc_small m u hs) (ext_small m u hs) _ _

include hs in
lemma grad_zero_beyond (k : Fin (n + 1)) (hk : m < k.val) : gradient softC u k = 0 := by
  rw [grad_comp]
  exact dsoft_delta_zero _ _ m k.val hk (ext_small m u hs)

include hs in
lemma fC_trunc : fC (trunc (m + 1) u) = fC u := by
  unfold fC
  rw [softC_trunc m u hs, pen_trunc m u hs]

include hs in
lemma fgrad_trunc : fgrad (trunc (m + 1) u) = fgrad u := by
  unfold fgrad
  rw [grad_trunc m u hs, pgrad_trunc m u hs]

include hs in
lemma fgrad_zero_beyond (k : Fin (n + 1)) (hk : m < k.val) : fgrad u k = 0 := by
  rw [fgrad_apply, grad_zero_beyond m u hs k hk, pgrad_zero_beyond m u hs k hk.le, add_zero]

end truncation

end LongTails.Proofs.AgingChainField
