import LongTails.Algorithms.GaussNewtonConjugateGradient
import LongTails.Proofs.Execution
import LongTails.Proofs.GaussNewton.CGModel
import LongTails.Proofs.GaussNewton.ConvexInnerLower

open OracleTemplate LongTails.GaussNewtonInner
open LongTails.Algorithms.GaussNewtonConjugateGradient
open scoped RealInnerProductSpace
noncomputable section
namespace GaussNewtonJMLR.CG

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma model_execution (I : Instance E Y) (M : ℝ) (O : Oracle (Option E) E) (h : Exact I M O)
    (j : ℕ) (s : (method E).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (method E) (fun _ ↦ j+1) s ξ =
      (iterate (hessian I.r I.J M) (-(‖I.r‖⁻¹ • I.J.adjoint I.r)) j).x := by
  let A := method E
  let H := hessian I.r I.J M
  let b := -(‖I.r‖⁻¹ • I.J.adjoint I.r)
  let update := fun st : A.State ↦ A.update st (product I M (A.query st).2)
  have path (k : ℕ) : update^[k+1] (A.initial s) = some (iterate H b k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      rfl
  rw [execute_eq_of_answer_eq O (product I M) (fun hist q σ ↦ h hist (0,q) σ),execute_iterate]
  change A.output (update^[j+1] (A.initial s)) = _
  rw [path]
  rfl

lemma reachable (I : Instance E Y) (M : ℝ) (A : Algorithm (Option E) E E)
    (ha : SpanAlgorithm A) (s : A.Seed) (n : ℕ) :
    execute {answer := fun _ q _ ↦ product I M q.2} A (fun _ ↦ n) s ∈
      Krylov.space (I.J.adjoint.toLinearMap.comp I.J.toLinearMap) (I.J.adjoint I.r) n := by
  let H := I.J.adjoint.toLinearMap.comp I.J.toLinearMap
  let S := Krylov.space H (I.J.adjoint I.r)
  obtain ⟨V,init,query,output,update⟩ := ha
  let next := fun st : A.State ↦ A.update st (product I M (A.query st).2)
  have mem (k : ℕ) : V (next^[k] (A.initial s)) ≤ S k := by
    induction k with
    | zero => exact init s
    | succ k ih =>
      let st := next^[k] (A.initial s)
      have mono := Krylov.mono_succ H (I.J.adjoint I.r) k
      have resp : product I M (A.query st).2 ∈ S (k+1) := by
        cases eq : (A.query st).2 with
        | none => exact (S _).neg_mem ((S _).smul_mem _ (Krylov.seed_mem _ _ _))
        | some v =>
          have hv := ih (query st v eq)
          exact (S _).add_mem ((S _).smul_mem _ (Krylov.next_mem H _ hv)) ((S _).smul_mem _ (mono hv))
      rw [Function.iterate_succ_apply']
      exact (update st _).trans (sup_le (ih.trans mono) ((Submodule.span_singleton_le_iff_mem _ _).mpr resp))
  rw [execute_iterate]
  exact mem n (output _)

end GaussNewtonJMLR.CG
