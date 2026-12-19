import LongTails.Proofs.StrongComponentReduction
import LongTails.Proofs.NestedComponentTuning
import LongTails.Proofs.NestedComponentInstance

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LongTails.Proofs.NestedComponentExecution

open OracleTemplate MeasureTheory LongTails.Setups.StrongFiniteSumHessian
open LongTails.Setups.ConvexFiniteSumMeanSquareHessian (Instance Point objective)
open NestedComponentSearch NestedComponentGeometry NestedComponentTree
open ComponentHessianInstance ComponentHessianAveraging StrongComponentReduction

variable {p : Params}

lemma extract {W : Type} [Fintype W] (hw : 0 < Fintype.card W)
    (I : W → Instance p.toParams) (A : Method p.toParams) (b : Fin 1 → ℕ)
    (hI : ∀ w, spec.admissible p (I w) (exactOracle (I w)))
    {C : ℝ} (hC : 4 * p.ε < C)
    (hpoint : ∀ ω, C * Fintype.card W ≤ 4 * ∑ w, gap (I w) A (b 0) ω) :
    Failure p A b := by
  classical
  have hb : (fun _ : Fin 1 => b 0) = b := funext (fun i => congrArg b (Subsingleton.elim 0 i))
  unfold Failure
  by_contra h
  push Not at h
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  have hs (w) : Integrable (gap (I w) A (b 0)) (P : Measure _) ∧
      (∫ ω, gap (I w) A (b 0) ω ∂(P : Measure _)) ≤ p.ε := by
    have hh := (h (I w) (exactOracle (I w)) (hI w)).2
    rw [← hb] at hh
    exact hh
  have hi := fun w (_ : w ∈ (Finset.univ : Finset W)) => (hs w).1
  have hl := integral_mono (integrable_const _) ((integrable_finsetSum _ hi).const_mul 4) hpoint
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ hi] at hl
  have hu : (∑ w, ∫ ω, gap (I w) A (b 0) ω ∂(P : Measure _)) ≤ ∑ _w : W, p.ε :=
    Finset.sum_le_sum (fun w _ => (hs w).2)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  linarith [mul_lt_mul_of_pos_right hC (show (0:ℝ) < Fintype.card W by exact_mod_cast hw)]

lemma local_failure (hn : 0 < p.n) (hd : 0 < p.d) (hm : 0 < p.μ) (hH : 0 < p.H)
    {r : ℝ} (hr : 0 < r) (hrB : r ≤ scale p.n p.μ p.H) (hrR : r ≤ p.R)
    (A : Method p.toParams) (b : Fin 1 → ℕ) {k : ℕ} (hk : 5 ≤ k) (ht : 32*b 0 ≤ p.n*k)
    (he : 4*p.ε < p.μ*(lastRadius (scale p.n p.μ p.H) r k)^2) : Failure p A b := by
  classical
  let e : Point p.toParams := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₁ : ‖e‖ = 1 := by simp [e]
  let s := lastRadius (scale p.n p.μ p.H) r k
  obtain ⟨F,y,hready,hy,_,hh⟩ := tree hm hH e he₁ k hr hrB (start hn hm hH r)
  let I : Word p.n k → Instance p.toParams := fun w => ⟨F w,y w⟩
  have hI (w) := NestedComponentInstance.admissible hn hm hH (I w) (radius_le hr hrB k).1
    (hready w) (by simpa [I] using (hy w).trans hrR)
  have hw : 0 < Fintype.card (Word p.n k) := by
    have h : (0:ℝ) < Fintype.card (Word p.n k) := by rw [word_card]; positivity
    exact_mod_cast h
  apply NestedComponentExecution.extract hw I A b (fun w => (hI w).1) he
  intro ω
  let q := fun u => (A.query u).2
  let ok := fun w x => ‖x-y w‖ ≤ s
  let good := fun w => score q A.update A.output (b 0) (answer (F w)) (ok w) (A.initial ω.1)
  have hb : 2 * ∑ w, good w ≤ Fintype.card (Word p.n k) :=
    few q A.update A.output hn hk ht hh (A.initial ω.1)
  have hgap (w) : p.μ*s^2 * (1-good w) ≤ 2 * gap (I w) A (b 0) ω := by
    let x := execute (exactOracle (I w)) A (fun _ => b 0) ω.1 ω.2
    have heq : x = A.output ((fun u => A.update u (answer (F w) (q u)))^[b 0] (A.initial ω.1)) := by
      have hξ : ω.2 = fun _ : ℕ => () := Subsingleton.elim _ _
      unfold x
      rw [hξ]
      exact execute_iterate (answer (F w)) A _ _
    have hv := (hI w).2 x
    change p.μ/2 * ‖x-y w‖^2 ≤ _ at hv
    change p.μ*s^2 * (1-good w) ≤ 2 * (objective (I w) x - objective (I w) (I w).xstar)
    unfold good score
    rw [← heq]
    split
    · nlinarith [mul_nonneg hm.le (sq_nonneg ‖x-y w‖)]
    · rename_i h
      have hlt : s < ‖x-y w‖ := lt_of_not_ge h
      have hs : 0 < s := (radius_le hr hrB k).1
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hlt.le 2) hm.le]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hgap w)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  change p.μ*s^2 * Fintype.card (Word p.n k) ≤ _
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ p.μ*s^2 by positivity)]

end LongTails.Proofs.NestedComponentExecution
