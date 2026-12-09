import LongTails.GaussNewtonInner
import LongTails.Proofs.GaussNewton.CGIterates

noncomputable section
open OracleTemplate
open scoped RealInnerProductSpace
namespace LongTails.Algorithms.GaussNewtonConjugateGradient

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def method : Algorithm (Option E) E E := by
  classical
  exact {
    State := Option (GaussNewtonJMLR.CG.State E)
    initial := fun _ ↦ none
    query := fun s ↦ (0, s.map (·.p))
    update := fun s v ↦ match s with
      | none => some ⟨0,v,v⟩
      | some z => some (if z.r = 0 then z else
          let a := ‖z.r‖^2 / inner ℝ v z.p
          let r := z.r - a • v
          ⟨z.x+a • z.p,r,r+(‖r‖^2/‖z.r‖^2) • z.p⟩)
    output := fun s ↦ (s.map (·.x)).getD 0
  }

end LongTails.Algorithms.GaussNewtonConjugateGradient
