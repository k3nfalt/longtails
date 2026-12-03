import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPublicRotation

noncomputable def transverse (θ : ℝ) : ℕ → ℝ
  | 0 => θ - 1 / 2
  | k + 1 =>
      let y := transverse θ k
      if y < 0 then y + θ else y + θ - 1

lemma transverse_mem {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (k : ℕ) :
    θ - 1 ≤ transverse θ k ∧ transverse θ k < θ := by
  induction k with
  | zero => dsimp [transverse]; constructor <;> linarith
  | succ k ih =>
    rw [transverse]
    split <;> constructor <;> linarith

lemma transverse_congr (θ : ℝ) (k : ℕ) :
    ∃ m : ℤ, transverse θ k = ((k : ℝ) + 1) * θ - 1 / 2 - m := by
  induction k with
  | zero => exact ⟨0, by simp [transverse]⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rw [transverse]
    split
    · exact ⟨m, by rw [hm, Nat.cast_succ]; ring⟩
    · exact ⟨m + 1, by rw [hm, Nat.cast_succ, Int.cast_add, Int.cast_one]; ring⟩

lemma transverse_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (k : ℕ) :
    transverse θ k = 0 ↔ ∃ m : ℤ, ((k : ℝ) + 1) * θ = m + 1 / 2 := by
  obtain ⟨j, hj⟩ := transverse_congr θ k
  obtain ⟨hl, hu⟩ := transverse_mem hθ hθ' k
  constructor
  · intro h
    exact ⟨j, by linarith⟩
  · rintro ⟨m, hm⟩
    have hval : transverse θ k = ((m - j : ℤ) : ℝ) := by rw [Int.cast_sub]; linarith
    have hlo : (-1 : ℝ) < ((m - j : ℤ) : ℝ) := by linarith
    have hhi : ((m - j : ℤ) : ℝ) < 1 := by linarith
    have hlo' : (-1 : ℤ) < m-j := by exact_mod_cast hlo
    have hhi' : m-j < (1 : ℤ) := by exact_mod_cast hhi
    have hzero : m-j=0 := by omega
    simpa only [hzero, Int.cast_zero] using hval

end LongTails.Proofs.SeparableLogisticPublicRotation
