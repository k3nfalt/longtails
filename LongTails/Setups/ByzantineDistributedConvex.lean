import LongTails.TemplateDistributed
import LongTails.Setups.StochasticGeneralizedSmoothAndConvex
import LongTails.Setups.StochasticSmoothAndConvex
import LongTails.Setups.AdaptiveHeavyTailSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open MeasureTheory

namespace LongTails.Setups.ByzantineDistributedConvex

open DistributedTemplate
open LongTails.Setups.StochasticSmoothAndConvex
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex

structure Params where
  d : ℕ
  n : ℕ+
  f : ℕ
  m : ℕ+
  Ω : Type
  [measurableΩ : MeasurableSpace Ω]
  h : Fin n → Time
  l : Time
  b : Time
  L : ℝ
  R : ℝ
  σ : ℝ
  B : ℝ
  ε : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

attribute [instance] Params.measurableΩ

abbrev Point (p : Params) := LongTails.Setups.AdaptiveHeavyTailSimplex.Vector p.d

noncomputable def groups (p : Params) : ℕ := 3 * p.f + 1

noncomputable def groupSize (p : Params) : ℕ := p.n / groups p

noncomputable def groupWorker (p : Params) (q : Fin (groups p)) (r : Fin (groupSize p)) :
    Fin p.n :=
  ⟨q.val * groupSize p + r.val, by
    have hq := q.isLt
    have hr := r.isLt
    have hs : groups p * groupSize p ≤ p.n := by
      simpa [groupSize, Nat.mul_comm] using Nat.div_mul_le_self (p.n : ℕ) (groups p)
    have h1 : q.val * groupSize p + r.val < (q.val + 1) * groupSize p := by
      rw [Nat.succ_mul]
      omega
    have h2 : (q.val + 1) * groupSize p ≤ groups p * groupSize p :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
    omega⟩

abbrev GroupSample (p : Params) := Fin (groups p) → Fin (groupSize p) → p.Ω
abbrev Samples (p : Params) := ℕ → GroupSample p

noncomputable def roundTime (p : Params) : Time :=
  (p.m : ℕ) * Finset.univ.sup p.h + p.l + p.b * p.d

structure RoundQuery (p : Params) where
  point : Point p
  round : ℕ

abbrev RoundReply (p : Params) := Fin (groups p) → Point p

noncomputable def roundMeans (p : Params)
    (g : Fin p.n → Point p → p.Ω → Point p) (x : Point p)
    (ω : GroupSample p) : RoundReply p :=
  fun q => (groupSize p : ℝ)⁻¹ • ∑ r : Fin (groupSize p), g (groupWorker p q r) x (ω q r)

abbrev ComputeQuery (p : Params) := RoundQuery p
abbrev ComputeReply (p : Params) := RoundReply p
abbrev CommReply (_p : Params) := Unit

structure ComputationState (p : Params) where
  pending : Option (Time × RoundQuery p)
  seed : Samples p
  used : ℕ

noncomputable def computation (p : Params)
    (g : Fin p.n → Point p → p.Ω → Point p) :
    ComputationOracle (RoundQuery p) (RoundReply p) (Samples p) 1 where
  State := ComputationState p
  initial _ seed := ⟨none, seed, 0⟩
  submit _ s time query :=
    match s.pending with
    | none => { s with pending := some (time + roundTime p, query) }
    | some _ => s
  answer _ s time :=
    match s.pending with
    | none => none
    | some (finish, query) =>
        if finish ≤ time then
          some (roundMeans p g query.point (s.seed query.round),
            { s with pending := none, used := s.used + 1 })
        else none

noncomputable def communication (p : Params) : CommunicationOracle Unit (Samples p) 1 where
  State := Unit
  initial _ := ()
  submit s _ _ _ := s
  answer _ _ := none

noncomputable def system (p : Params) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) :
    Oracle (ComputeQuery p) (ComputeReply p) (CommReply p) 1 where
  Seed := Samples p
  law := P
  computation := computation p g
  communication := communication p

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  numWorkers _ := 1
  Instance p := Point p → ℝ
  ComputeQuery := ComputeQuery
  ComputeReply := ComputeReply
  CommReply := CommReply
  Output p := Point p
  publicInput p := p
  valid p :=
    3 * p.f < (p.n : ℕ) ∧ 0 < p.L ∧ 0 < p.R ∧ 0 ≤ p.σ ∧ 0 ≤ p.B ∧ 0 < p.ε ∧
      p.ε ≥ 64 * Real.sqrt 2 * Real.sqrt (p.d : ℝ) * p.σ * p.R *
        Real.sqrt ((3 * (p.f : ℝ) + 1) / ((p.m : ℝ) * (p.n : ℝ))) ∧
      p.ε ≥ 8 * (p.d : ℝ) * p.σ ^ 2 * (3 * (p.f : ℝ) + 1) /
        (((p.m : ℝ) * (p.n : ℝ)) * p.L)
  admissible p obj O :=
    ConvexOn ℝ Set.univ obj ∧
    (∀ x, HasGradientAt obj (gradient obj x) x) ∧
    (∀ x y, ‖gradient obj x - gradient obj y‖ ≤ p.L * ‖x - y‖) ∧
    (∃ xstar, IsMinOn obj Set.univ xstar ∧ ‖p.x0 - xstar‖ ≤ p.R) ∧
    ∃ (S : Finset (Fin p.n)) (g : Fin p.n → Point p → p.Ω → Point p)
      (μ : Fin p.n → ProbabilityMeasure p.Ω)
      (P : ProbabilityMeasure (Samples p)),
      S.card ≤ p.f ∧
      O = system p g P ∧
      IID (fun k (ξ : Samples p) => ξ k)
        (Measure.pi fun q : Fin (groups p) =>
          Measure.pi fun r : Fin (groupSize p) => (μ (groupWorker p q r) : Measure _))
        (P : Measure _) ∧
      (∀ i, Measurable (Function.uncurry (g i))) ∧
      (∀ i, i ∉ S → ∀ x ω, g i x ω = gradient obj x) ∧
      (∀ i, i ∉ S →
        IsStochasticGradient (Point p) p.Ω (μ i) obj (g i) (p.σ / Real.sqrt (p.m : ℝ))) ∧
      (∀ i ∈ S, ∀ x ω, ‖g i x ω‖ ≤ p.B)
  successful p obj output P :=
    Measurable output ∧
    ∃ xstar, IsMinOn obj Set.univ xstar ∧
      Integrable (fun ω => obj (output ω) - obj xstar) (P : Measure _) ∧
      (∫ ω, obj (output ω) - obj xstar ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.ByzantineDistributedConvex
