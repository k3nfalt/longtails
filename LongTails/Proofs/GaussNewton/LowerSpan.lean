import Mathlib

noncomputable section
namespace GaussNewton.Lower

open Submodule Set

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coords (n k : ℕ) : Submodule ℝ (V n) where
  carrier := {x | ∀ i : Fin n, k ≤ i.val → x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [PiLp.add_apply, hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [PiLp.smul_apply, hx i hi]

lemma coords_mono (n : ℕ) : Monotone (coords n) :=
  fun _ _ h _ hx i hi ↦ hx i (h.trans hi)

def seen {E U : Type*} [AddCommGroup E] [Module ℝ E] (rows : ℕ → U → E) (k : ℕ) :
    Submodule ℝ E :=
  span ℝ {v | ∃ i < k, ∃ u, rows i u = v}

theorem one_coordinate {E U : Type*} [AddCommGroup E] [Module ℝ E]
    (H : ℕ → Submodule ℝ E) (hH : Monotone H) (x : ℕ → E) (rows : ℕ → U → E)
    (hx : ∀ i, x i ∈ seen rows i)
    (hg : ∀ i, x i ∈ H i → ∀ u, rows i u ∈ H (i+1)) :
    ∀ k, seen rows k ≤ H k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply span_le.mpr
    rintro _ ⟨i, hi, u, rfl⟩
    exact hH (Nat.succ_le_of_lt hi) (hg i (ih i hi (hx i)) u)

theorem last_coordinate_zero {n k : ℕ} (x : V n) (h : x ∈ coords n k)
    (i : Fin n) (hi : k ≤ i.val) : x i = 0 := h i hi

theorem scalar_span {g : ℝ} (hg : g ≠ 0) :
    span ℝ {v : ℝ | ∃ u : ℝ, g * u = v} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  apply subset_span
  exact ⟨x/g, by field_simp⟩

theorem rational_probe {F : ℝ → ℝ} {z ε : ℝ}
    (hc : ContinuousAt F z) (hz : F z = 0) (hε : 0 < ε) :
    ∃ q : ℚ, |F (q : ℝ)| < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show z < z+δ by linarith)
  refine ⟨q, ?_⟩
  simpa [Real.dist_eq, hz] using hd
    (show dist (q : ℝ) z < δ by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hl)]; linarith)

end GaussNewton.Lower
