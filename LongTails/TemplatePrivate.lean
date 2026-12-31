import LongTails.Template

open MeasureTheory

namespace OracleTemplate

universe uP uD uI uQ uR uO

structure PrivateSetup where
  numOracles : ℕ := 1
  Params : Type uP
  Public : Type uD
  Instance : Public → Type uI
  Query : Public → Type uQ
  Reply : Public → Type uR
  Output : Public → Type uO
  [outputMeasurable : ∀ p, MeasurableSpace (Output p)]
  publicInput : Params → Public
  neighbouring : (p : Params) → Instance (publicInput p) →
    Instance (publicInput p) → Prop
  valid : Params → Prop
  admissible : (p : Params) → Instance (publicInput p) →
    Oracle (Query (publicInput p)) (Reply (publicInput p)) numOracles → Prop
  privateLaw : (p : Params) → Instance (publicInput p) → Instance (publicInput p) →
    Measure (Output (publicInput p)) → Measure (Output (publicInput p)) → Prop
  successful : {Ω : Type} → [MeasurableSpace Ω] →
    (p : Params) → Instance (publicInput p) →
    (Ω → Output (publicInput p)) → ProbabilityMeasure Ω → Prop
  allowedAlgorithm : (p : Public) →
    Algorithm (Query p) (Reply p) (Output p) numOracles → Prop :=
    fun _ _ => True

attribute [instance] PrivateSetup.outputMeasurable

def DP {Ω : Type} [MeasurableSpace Ω] (ε δ : ℝ)
    (μ ν : Measure Ω) : Prop :=
  ∀ S : Set Ω, MeasurableSet S →
    μ S ≤ ENNReal.ofReal (Real.exp ε) * ν S + ENNReal.ofReal δ

def PrivateConvergence (S : PrivateSetup)
    (budget : S.Params → Fin S.numOracles → ℕ) : Prop :=
  ∃ makeAlgorithm : (p : S.Public) →
      Algorithm (S.Query p) (S.Reply p) (S.Output p) S.numOracles,
    ∀ p, S.valid p →
      ∀ (I : S.Instance (S.publicInput p))
        (oracle : Oracle (S.Query (S.publicInput p))
          (S.Reply (S.publicInput p)) S.numOracles),
        S.admissible p I oracle →
          let A := makeAlgorithm (S.publicInput p)
          let result := fun seed : A.Seed × ((k : ℕ) → oracle.Seed k) =>
            execute oracle A (budget p) seed.1 seed.2
          let P : ProbabilityMeasure (A.Seed × ((k : ℕ) → oracle.Seed k)) :=
            ⟨(A.law : Measure _).prod (oracle.law : Measure _), inferInstance⟩
          S.successful p I result P ∧
          ∀ (I' : S.Instance (S.publicInput p))
            (oracle' : Oracle (S.Query (S.publicInput p))
              (S.Reply (S.publicInput p)) S.numOracles),
            S.neighbouring p I I' → S.admissible p I' oracle' →
              let result' := fun seed : A.Seed × ((k : ℕ) → oracle'.Seed k) =>
                execute oracle' A (budget p) seed.1 seed.2
              let P' : ProbabilityMeasure (A.Seed × ((k : ℕ) → oracle'.Seed k)) :=
                ⟨(A.law : Measure _).prod (oracle'.law : Measure _), inferInstance⟩
              S.privateLaw p I I' ((P : Measure _).map result)
                ((P' : Measure _).map result')

end OracleTemplate
