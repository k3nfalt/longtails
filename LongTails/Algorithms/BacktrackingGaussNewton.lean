import LongTails.Algorithms.GaussNewton

noncomputable section
namespace LongTails.Algorithms.GaussNewton

open OracleTemplate LongTails.GaussNewtonOracle
variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def accepts (three strong : Bool) (x : E) (r : Reply E Y) (M : ℝ) : Prop :=
  let v := step three M r
  ‖r.value (x+v)‖ ≤ localModel three r.residual r.jacobian M v ∧
    (strong = true → ‖r.value (x+v)‖ ≤ ‖r.residual + r.jacobian v‖ + M/2*‖v‖^2)

def firstTrial (three strong : Bool) (x : E) (r : Reply E Y) (s : ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, accepts three strong x r (2^i*s) then Nat.find h else 0

def backtracking (three strong : Bool) (initial : ℝ) : Algorithm E (Reply E Y) E where
  State := E × ℝ
  initial _ := (0,initial)
  query t := (0,t.1)
  update t r :=
    let M := 2^(firstTrial three strong t.1 r t.2)*t.2
    (t.1 + step three M r, M/2)
  output t := t.1

end LongTails.Algorithms.GaussNewton
