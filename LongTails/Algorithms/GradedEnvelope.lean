import LongTails.Algorithms.QueryPlan
import LongTails.Algorithms.DampedAccelerated
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LongTails.Algorithms.GradedEnvelope

open OracleTemplate

noncomputable section

def weight (b : ℝ) : ℝ := 1 / (2 * b)

def radiusSq (b : ℝ) : ℝ := 1 / (32 * b)

def scale (L b : ℝ) (i : ℕ) : ℝ := L / (b ^ 2) ^ i

def rate (L b : ℝ) (i : ℕ) : ℝ := (1 - radiusSq b) * scale L b (i + 1)

def slack (b e : ℝ) (n : ℕ) : ℝ := e * (1 + weight b / 2) ^ n

def request (b e : ℝ) (n : ℕ) : ℝ := min 1 (slack b e n / 4)

def steps (b e : ℝ) : ℕ := ⌈5 * b * Real.log (128 * b ^ 3 / e)⌉₊

def work (cost : ℝ → ℕ) (b e : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => work cost b e n + cost (request b e n)

def calls (b : ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 1
  | i + 1, e => work (calls b i) b e (steps b e)

def total (b : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => total b i + calls b (i + 1) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blend (θ : ℝ) (x z : E) : E := (1 - θ) • x + θ • z

def point (ρ : ℝ) (c t : E) : E := c - (1 / ρ) • t

def step (θ : ℝ) (s : E × E) (v : E) : E × E :=
  let w := blend θ s.2 v
  (blend θ s.1 w, w)

def solve {cost : ℝ → ℕ} (child : (δ : ℝ) → E → QueryPlan E E E (cost δ))
    (b e ρ : ℝ) (c : E) : (n : ℕ) → E × E → QueryPlan E E (E × E) (work cost b e n)
  | 0, s => .done s
  | n + 1, s =>
      let y := point ρ c (blend (weight b) s.1 s.2)
      (child (request b e n) y).bind fun v =>
        solve child b e ρ c n (step (weight b) s v)

def estimate (L b : ℝ) : (i : ℕ) → (e : ℝ) → E → QueryPlan E E E (calls b i e)
  | 0, _, x => .ask x fun v => .done v
  | i + 1, e, c =>
      (solve (cost := calls b i) (estimate L b i) b e (rate L b i) c (steps b e) (0, 0)).map
        Prod.snd

def recover (L b : ℝ) : (i : ℕ) → E → QueryPlan E E E (total b i)
  | 0, x => .done x
  | i + 1, c =>
      (solve (cost := calls b i) (estimate L b i) b 1 (rate L b i) c (steps b 1) (0, 0)).bind
        fun s => recover L b i (point (rate L b i) c s.1)

def output (L b : ℝ) (d : ℕ) (x : E) : Algorithm E E E :=
  QueryPlan.algorithm (⟨MeasureTheory.Measure.dirac (), inferInstance⟩ :
    MeasureTheory.ProbabilityMeasure Unit) x x (total b d) (fun _ => recover L b d x)

def selectedOutput (L R ε α : ℝ) (K : ℕ) (x : E) : Algorithm E E E :=
  let T := L * R ^ 2 / ε
  let A := T / (1 - α)
  if 7 * Real.sqrt A + 11 * α ^ 2 * A ≤ K then
    RelativeErrorConvex.dampedAccelerated L (RelativeErrorConvex.damping α K) x
  else
    let d := ⌈Real.log (2 + T) / (2 * Real.log (1 / (32 * α ^ 2)))⌉₊
    let b := Real.exp (Real.log (2 + T) / (2 * d))
    output L b d x

end

end LongTails.Algorithms.GradedEnvelope
