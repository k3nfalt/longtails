import LongTails.Algorithms.AcceleratedProxLinear

open OracleTemplate LongTails.GaussNewtonOracle
noncomputable section
namespace LongTails.Algorithms.ProxLinear

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def trialPass (h : Y → ℝ) (t : Iterate E × ℝ) (r : Reply E Y) : Prop :=
  let y := average t.2 t.1 t.1.u
  let x := (advance t.2 (compositeProx h) t.1 r).x
  h (r.value x) ≤ h (r.residual + r.jacobian (x-y)) + t.2/2*‖x-y‖^2

def adaptive (s₀ : ℝ) (h : Y → ℝ) : Algorithm E (Reply E Y) E := by
  classical
  exact {
    State := Iterate E × ℝ
    initial := fun _ ↦ (start 0,s₀)
    query := fun t ↦ (0,average t.2 t.1 t.1.u)
    update := fun t r ↦ if trialPass h t r then (advance t.2 (compositeProx h) t.1 r,t.2/2)
      else (t.1,2*t.2)
    output := fun t ↦ t.1.x
  }

end LongTails.Algorithms.ProxLinear
