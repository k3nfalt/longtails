import LongTails.TemplateDistributed
import LongTails.Setups.StochasticGeneralizedSmoothAndConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Finset.Lattice.Fold

open MeasureTheory DistributedTemplate

namespace LongTails.Setups.TimedPairedGradients

open StochasticGeneralizedSmoothAndConvex (IID)

structure Params where
  d : ℕ
  m : ℕ
  Ω : Type
  [space : MeasurableSpace Ω]
  h : Time
  b : Time
  L : ℝ
  D : ℝ
  S : ℝ
  σ : ℝ
  ε : ℝ

attribute [instance] Params.space

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)
abbrev Samples (p : Params) := ℕ → ℕ → ℕ → p.Ω
abbrev Node (p : Params) := Fin (p.m + 1)
abbrev Inbox (p : Params) := Node p → List Bool
abbrev Value (p : Params) := Point p × Point p

inductive Policy (E : Type) : ℕ → Type
  | done (out : E × E) : Policy E 0
  | pair {k : ℕ} (x z : E) (next : E → E → Policy E k) : Policy E (k+1)

def runPairs {E Ω : Type} (g : E → Ω → E) :
    {k : ℕ} → Policy E k → (ℕ → Ω) → E × E
  | _, .done out, _ => out
  | _, .pair x z next, ξ =>
      runPairs g (next (g x (ξ 0)) (g z (ξ 0))) (fun i => ξ (i+1))

inductive Job (p : Params)
  | batch (k : ℕ) (x : Point p)
  | pairs (k : ℕ) (policy : Policy (Point p) k)

def calls {p : Params} : Job p → ℕ
  | .batch k _ => k
  | .pairs k _ => 2*k

noncomputable def evaluate {p : Params} (g : Point p → p.Ω → Point p) :
    Job p → (ℕ → p.Ω) → Value p
  | .batch k x, ξ => ((k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, g x (ξ i), 0)
  | .pairs _ policy, ξ => runPairs g policy ξ

structure Processor (p : Params) where
  samples : Samples p
  used : ℕ
  pending : Option (Time × Job p)

noncomputable def computation (p : Params) (g : Point p → p.Ω → Point p) :
    ComputationOracle (Job p) (Value p) (Samples p) (p.m+1) where
  State := Processor p
  initial _ ξ := ⟨ξ, 0, none⟩
  submit _ s time j :=
    if s.pending.isSome then s
    else { s with pending := some (time + calls j * p.h, j) }
  answer v s time := do
    let (finish, j) ← s.pending
    if finish ≤ time then
      some (evaluate g j (s.samples s.used v.val), { s with used := s.used+1, pending := none })
    else none

structure Port where
  sent : ℕ
  read : ℕ
  log : ℕ → Time × List Bool

abbrev Links (p : Params) := Node p → Port

def Complete {p : Params} (s : Links p) (k : ℕ) : Prop := ∀ i, k < (s i).sent

noncomputable def arrival {p : Params} (s : Links p) (k : ℕ) : Time :=
  Finset.univ.sup fun i => ((s i).log k).1

def incoming {p : Params} (s : Links p) (v : Node p) (k : ℕ) : Inbox p :=
  fun i => if (v = 0 ∧ i ≠ 0) ∨ (v ≠ 0 ∧ i = 0) then ((s i).log k).2 else []

def Ready {p : Params} (s : Links p) (v : Node p) (t : Time) : Prop :=
  Complete s (s v).read ∧ arrival s (s v).read ≤ t

noncomputable def communication (p : Params) :
    CommunicationOracle (Inbox p) (Samples p) (p.m+1) := by
  classical
  exact {
    State := Links p
    initial := fun _ _ => ⟨0, 0, fun _ => (0, [])⟩
    submit := fun s t v q =>
      let a := s v
      if a.read < a.sent then s else
        Function.update s v { a with sent := a.sent + 1, log := Function.update a.log a.sent (t + p.b * q.2.length, q.2) }
    answer := fun s t =>
      if h : ∃ v, Ready s v t then
        let v := Classical.choose h
        some ((v, incoming s v (s v).read), Function.update s v { s v with read := (s v).read + 1 })
      else none }

noncomputable def system (p : Params) (g : Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) :
    Oracle (Job p) (Value p) (Inbox p) (p.m+1) where
  Seed := Samples p
  law := P
  computation := computation p g
  communication := communication p

structure Model (p : Params) (f : Point p → ℝ) (g : Point p → p.Ω → Point p)
    (μ : Measure p.Ω) (r : Point p) : Prop where
  convex : ConvexOn ℝ Set.univ f
  grad : ∀ x, HasGradientAt f (gradient f x) x
  smooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖
  minimum : IsMinOn f Set.univ r
  radius : ‖r‖ ≤ p.D
  measurable : Measurable (Function.uncurry g)
  integrable : ∀ x, Integrable (g x) μ
  unbiased : ∀ x, (∫ ω, g x ω ∂μ) = gradient f x
  second : ∀ x, Integrable (fun ω => ‖g x ω - gradient f x‖^2) μ
  noise : ∀ x, (∫ ω, ‖g x ω - gradient f x‖^2 ∂μ) ≤ p.σ^2
  variation : ∀ x z, (∫ ω, ‖(g x ω - gradient f x) - (g z ω - gradient f z)‖^2 ∂μ) ≤
    p.S^2 * ‖x - z‖^2

structure Valid (p : Params) : Prop where
  compute : 0 < p.h
  workers : 0 < p.m
  smooth : 0 < p.L
  radius : 0 < p.D
  variation : 0 ≤ p.S
  noise : 0 ≤ p.σ
  accuracy : 0 < p.ε

abbrev spec : Setup where
  Params := Params
  Public := Params
  numWorkers p := ⟨p.m + 1, Nat.succ_pos _⟩
  Instance p := Point p → ℝ
  ComputeQuery := Job
  ComputeReply := Value
  CommReply := Inbox
  Output := Point
  publicInput := id
  valid := Valid
  admissible p f O :=
    ∃ (g : Point p → p.Ω → Point p) (μ : ProbabilityMeasure p.Ω)
      (ν : ProbabilityMeasure (ℕ → p.Ω)) (η : ProbabilityMeasure (ℕ → ℕ → p.Ω))
      (P : ProbabilityMeasure (Samples p)) (r : Point p),
      IID (fun k (ξ : ℕ → p.Ω) => ξ k) (μ : Measure _) (ν : Measure _) ∧
      IID (fun k (ξ : ℕ → ℕ → p.Ω) => ξ k) (ν : Measure _) (η : Measure _) ∧
      IID (fun k (ξ : Samples p) => ξ k) (η : Measure _) (P : Measure _) ∧
      Model p f g (μ : Measure _) r ∧ O = system p g P
  successful p f output P :=
    Measurable output ∧ ∃ r, IsMinOn f Set.univ r ∧
      Integrable (fun ω => f (output ω) - f r) (P : Measure _) ∧
      (∫ ω, f (output ω) - f r ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.TimedPairedGradients
