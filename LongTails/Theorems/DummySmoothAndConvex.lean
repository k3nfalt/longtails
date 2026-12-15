import LongTails.Setups.SmoothAndConvex
import LongTails.Theorems.AcceleratedConvex

namespace OracleTemplate.DummySmoothAndConvex

open LongTails.Setups.SmoothAndConvex MeasureTheory

universe u

def successfulTimes (A : (p : Public.{u}) → Algorithm p.E p.E p.E) (q : Params.{u}) : Set ℕ :=
  let a := A q.toPublic
  {t | ∀ (f : q.E → ℝ) (oracle : Oracle q.E q.E), spec.admissible q f oracle →
    spec.successful q f
      (fun ω : a.Seed × ((k : ℕ) → oracle.Seed k) => execute oracle a (fun _ => t) ω.1 ω.2)
      ⟨(a.law : Measure _).prod (oracle.law : Measure _), inferInstance⟩}

def feasible : Set ℕ :=
  {c | ∃ A, ∀ q : Params.{u}, spec.valid q →
    ∃ t ∈ successfulTimes A q, t ≤ max 1 ⌈Real.sqrt (c * q.L * q.R ^ 2 / q.ε)⌉₊}

private lemma attained : sInf feasible.{u} ∈ feasible.{u} := by
  apply Nat.sInf_mem
  obtain ⟨A, h, _⟩ := Gradient.AcceleratedConvex.result.{u}
  refine ⟨2, A, fun q hq => ⟨Gradient.AcceleratedConvex.budget q 0, h q hq, ?_⟩⟩
  simp only [Nat.cast_ofNat]
  exact le_rfl

noncomputable def optimal := Classical.choose attained.{u}

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  sInf (successfulTimes optimal q)

theorem result : Convergence LongTails.Setups.SmoothAndConvex.spec budget := by
  refine ⟨optimal, ?_, fun _ _ => trivial⟩
  intro q hq
  obtain ⟨t, ht, _⟩ := Classical.choose_spec attained q hq
  exact Nat.sInf_mem (s := successfulTimes optimal q) ⟨t, ht⟩

end OracleTemplate.DummySmoothAndConvex
