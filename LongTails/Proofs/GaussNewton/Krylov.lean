import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open Submodule
namespace GaussNewtonJMLR.Krylov
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def space (A : Module.End ℝ V) (b : V) : ℕ → Submodule ℝ V
  | 0 => ⊥
  | k+1 => Submodule.span ℝ {b} ⊔ (space A b k).map A

theorem mono_succ (A : Module.End ℝ V) (b : V) (k : ℕ) :
    space A b k ≤ space A b (k+1) := by
  induction k with
  | zero => exact bot_le
  | succ k ih => exact sup_le_sup_left (map_mono ih) _

theorem seed_mem (A : Module.End ℝ V) (b : V) (k : ℕ) : b ∈ space A b (k+1) :=
  Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton b))

theorem next_mem (A : Module.End ℝ V) (b : V) {v : V} {k : ℕ} (hv : v ∈ space A b k) :
    A v ∈ space A b (k+1) := Submodule.mem_sup_right ⟨v, hv, rfl⟩

theorem span_powers (A : Module.End ℝ V) (b : V) (k : ℕ) :
    space A b k = Submodule.span ℝ {v | ∃ j < k, (A ^ j) b = v} := by
  induction k with
  | zero => simp [space]
  | succ k ih =>
    apply le_antisymm
    · change _ ⊔ _ ≤ _
      apply sup_le
      · apply Submodule.span_le.mpr
        rintro v (rfl : v = b)
        exact Submodule.subset_span ⟨0, by omega, by simp⟩
      · rw [ih, Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro v ⟨z, ⟨j, hj, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨j+1, by omega, by simp [pow_succ', Module.End.mul_apply]⟩
    · apply Submodule.span_le.mpr
      rintro v ⟨j, hj, rfl⟩
      cases j with
      | zero => simpa using seed_mem A b k
      | succ j =>
        rw [pow_succ', Module.End.mul_apply]
        apply next_mem
        rw [ih]
        exact Submodule.subset_span ⟨j, by omega, rfl⟩

private theorem shift_le (A : Module.End ℝ V) (b : V) (t : ℝ) (k : ℕ) :
    space (A + t • LinearMap.id) b k ≤ space A b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change _ ⊔ _ ≤ _
    refine sup_le le_sup_left ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (space A b (k+1)).add_mem (next_mem A b (ih hv))
      ((space A b (k+1)).smul_mem t (mono_succ A b k (ih hv)))

theorem shift_invariant (A : Module.End ℝ V) (b : V) (t : ℝ) (k : ℕ) :
    space (A + t • LinearMap.id) b k = space A b k := by
  refine le_antisymm (shift_le A b t k) ?_
  have he : (A + t • LinearMap.id) + (-t) • LinearMap.id = A := by rw [neg_smul]; abel
  calc
    space A b k = space ((A + t • LinearMap.id) + (-t) • LinearMap.id) b k :=
      congrArg (fun H : Module.End ℝ V ↦ space H b k) he.symm
    _ ≤ _ := shift_le (A + t • LinearMap.id) b (-t) k

theorem contained (A : Module.End ℝ V) (b : V) (S : Submodule ℝ V)
    (hb : b ∈ S) (hA : ∀ v ∈ S, A v ∈ S) (k : ℕ) : space A b k ≤ S := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    change _ ⊔ _ ≤ _
    apply sup_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb)
    · rintro _ ⟨v, hv, rfl⟩
      exact hA v (ih hv)

theorem row_space {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (J : V →ₗ[ℝ] Y) (T : Y →ₗ[ℝ] V)
    (r : Y) (k : ℕ) : space (T.comp J) (T r) k ≤ LinearMap.range T :=
  contained (T.comp J) (T r) (LinearMap.range T) ⟨r, rfl⟩ (fun v _ ↦ ⟨J v, rfl⟩) k

theorem breakdown_solution [FiniteDimensional ℝ V] (A : Module.End ℝ V) (b : V) (k : ℕ)
    (hstop : space A b (k+1) = space A b k) (t : ℝ)
    (hinj : Function.Injective (A + t • LinearMap.id : Module.End ℝ V)) {z : V}
    (hz : (A + t • LinearMap.id : Module.End ℝ V) z = b) : z ∈ space A b k := by
  let S := space A b k
  let H : Module.End ℝ V := A + t • LinearMap.id
  have hb : b ∈ S := by simpa only [hstop] using seed_mem A b k
  have preserves (v : V) (hv : v ∈ S) : H v ∈ S := by
    apply S.add_mem _ (S.smul_mem t hv)
    simpa only [hstop] using next_mem A b hv
  let R := H.restrict preserves
  have hR : Function.Injective R := by
    intro a c h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hR) (⟨b, hb⟩ : S)
  have he : H (u : V) = b := congrArg Subtype.val hu
  exact hinj (hz.trans he.symm) ▸ u.property

end
end GaussNewtonJMLR.Krylov
