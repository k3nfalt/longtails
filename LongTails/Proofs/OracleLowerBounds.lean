import LongTails.Definitions.FixedSetup
import LongTails.Template
import Mathlib.Data.ENat.Lattice

namespace OracleTemplate

lemma convergence_fixed {S : Setup} {budget : S.Params → Fin S.numOracles → ℕ}
    (p : S.Params) (h : Convergence S budget) :
    Convergence (fixedSetup S p) (fun _ ↦ budget p) := by
  obtain ⟨make, correct, allowed⟩ := h
  exact ⟨make, fun _ hp ↦ correct p hp, fun _ hp ↦ allowed p hp⟩

def LowerBound (S : Setup) (budget : S.Params → Fin S.numOracles → ℕ) : Prop :=
  ¬ Convergence S budget

noncomputable def Complexity (S : Setup) : ℕ∞ :=
  sInf {n | ∃ N : ℕ, n = (N : ℕ∞) ∧ Convergence S (fun _ _ ↦ N)}

lemma complexity_le {S : Setup} {N : ℕ}
    (h : Convergence S (fun _ _ ↦ N)) : Complexity S ≤ N :=
  sInf_le ⟨N, rfl, h⟩

lemma complexity_ge {S : Setup} {N : ℕ}
    (h : ∀ n < N, LowerBound S (fun _ _ ↦ n)) : (N : ℕ∞) ≤ Complexity S := by
  apply le_sInf
  rintro _ ⟨n, rfl, hn⟩
  have hN : N ≤ n := by
    by_contra hN
    exact h n (Nat.lt_of_not_ge hN) hn
  exact_mod_cast hN

lemma complexity_eq_top {S : Setup}
    (h : ∀ n, LowerBound S (fun _ _ ↦ n)) : Complexity S = ⊤ := by
  have hempty : {n : ℕ∞ | ∃ N : ℕ, n = (N : ℕ∞) ∧
      Convergence S (fun _ _ ↦ N)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨N, _, hN⟩
    exact h N hN
  simp [Complexity, hempty]

lemma execute_zero {Query Reply Output : Type*} {numOracles : ℕ}
    (O : Oracle Query Reply numOracles) (A : Algorithm Query Reply Output numOracles)
    (seed : A.Seed) (oracleSeed : (k : ℕ) → O.Seed k) :
    execute O A (fun _ ↦ 0) seed oracleSeed = A.output (A.initial seed) := by
  simp only [execute, executeWithTrace, Finset.sum_const_zero]
  rfl

end OracleTemplate
