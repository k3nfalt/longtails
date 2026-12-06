import LongTails.GaussNewtonOracle

noncomputable section
namespace LongTails.GaussNewtonInner

open OracleTemplate Set
variable (E Y : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure Instance where
  r : Y
  J : E →L[ℝ] Y
  z : E

variable {E Y} [CompleteSpace E] [CompleteSpace Y]

def objective (I : Instance E Y) (M : ℝ) (v : E) : ℝ :=
  ‖I.r‖/2 + ‖I.r+I.J v‖^2/(2*‖I.r‖) + M/2*‖v‖^2

def gradient (I : Instance E Y) (M : ℝ) (v : E) : E :=
  ‖I.r‖⁻¹ • I.J.adjoint (I.r + I.J v) + M • v

def product (I : Instance E Y) (M : ℝ) : Option E → E
  | none => -(‖I.r‖⁻¹ • I.J.adjoint I.r)
  | some v => ‖I.r‖⁻¹ • I.J.adjoint (I.J v) + M • v

def Exact (I : Instance E Y) (M : ℝ) (O : Oracle (Option E) E) : Prop :=
  ∀ history q seed, O.answer history q seed = product I M q.2

def SpanAlgorithm (A : Algorithm (Option E) E E) : Prop :=
  ∃ V : A.State → Submodule ℝ E, (∀ seed, V (A.initial seed) ≤ ⊥) ∧
    (∀ state x, (A.query state).2 = some x → x ∈ V state) ∧
    (∀ state, A.output state ∈ V state) ∧
    ∀ state r, V (A.update state r) ≤ V state ⊔ Submodule.span ℝ {r}

end LongTails.GaussNewtonInner
