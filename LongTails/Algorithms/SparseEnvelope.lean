import LongTails.Algorithms.QueryPlan
import Mathlib.Analysis.InnerProductSpace.Basic

namespace LongTails.Algorithms.SparseEnvelope

open OracleTemplate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def prefixCost (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => C n + prefixCost C n

def cost (B : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | d + 1 => fun m => prefixCost (cost B d) (B + m)

def recoveryCost (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => recoveryCost B d + cost B (d + 1) 0

noncomputable def query (t : ℝ) (s : E × E) : E :=
  (1 + t)⁻¹ • (s.1 + t • s.2)

noncomputable def update (t μ : ℝ) (c : E) (s : E × E) (h : E) : E × E :=
  let z := s.2 - t • (s.2 - c + μ⁻¹ • h)
  ((1 - t) • s.1 + t • z, z)

noncomputable def prefixPlan {C : ℕ → ℕ}
    (child : (i : ℕ) → E → QueryPlan E E E (C i)) (t μ : ℝ) (c : E) :
    (n : ℕ) → QueryPlan E E (E × E) (prefixCost C n)
  | 0 => .done (c, c)
  | n + 1 => (prefixPlan child t μ c n).bind fun s =>
      (child n (query t s)).map (update t μ c s)

noncomputable def scale (L q : ℝ) (d : ℕ) : ℝ := L / q ^ d

noncomputable def gradientPlan (L q t : ℝ) (B : ℕ) :
    (d m : ℕ) → E → QueryPlan E E E (cost B d m)
  | 0, _, c => .ask c (fun h => .done h)
  | d + 1, m, c =>
      let μ := scale L q (d + 1)
      (prefixPlan (gradientPlan L q t B d) t μ c (B + m)).map fun s => μ • (c - s.1)

noncomputable def recoveryPlan (L q t : ℝ) (B : ℕ) :
    (d : ℕ) → E → QueryPlan E E E (recoveryCost B d)
  | 0, c => .done c
  | d + 1, c =>
      let μ := scale L q (d + 1)
      (prefixPlan (gradientPlan L q t B d) t μ c (B + 0)).bind fun s =>
        recoveryPlan L q t B d s.1

noncomputable def sparseEnvelopeOutput (L q t : ℝ) (B d : ℕ) (x0 : E) : Algorithm E E E :=
  QueryPlan.algorithm (⟨MeasureTheory.Measure.dirac (), inferInstance⟩ :
    MeasureTheory.ProbabilityMeasure Unit) x0 x0 (recoveryCost B d)
    (fun _ => recoveryPlan L q t B d x0)

end LongTails.Algorithms.SparseEnvelope
