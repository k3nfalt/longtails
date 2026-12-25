import LongTails.Algorithms.StrongGrowthConfidence
import LongTails.Proofs.HighProbabilityExecution

open OracleTemplate QueryPlan

noncomputable section

namespace LongTails.Proofs.StrongGrowthExecution

open LongTails.Algorithms.HighProbabilityStationarity
open LongTails.Algorithms.StrongGrowthConfidence
open HighProbabilityAdapted HighProbabilityExecution

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type}

abbrev Train (s : Schedule) (Ω : Type) := ℕ → Fin s.train → Ω

abbrev Exam (s : Schedule) (Ω : Type) := ℕ → Fin s.test → Ω

variable (s : Schedule) (g : E → Ω → E) (x : E)

def report (y : E) (v : Fin s.train → Ω) :=
  estimate s.ε s.k s.b (fun i => g y (v i))

def step (y : E) (v : Fin s.train → Ω) := normalizedStep s.η y (report s g y v)

def point (z : Train s Ω) (t : ℕ) := traj (step s g) x z t

def value (z : Train s Ω) (t : ℕ) := report s g (point s g x z t) (z t)

def flags (z : Train s Ω) (t : Fin s.rounds) := decide (‖value s g x z t‖ ≤ s.ε / 4)

def pool (z : Train s Ω) (τ : s.Seed) :=
  shortlist s τ (fun t => point s g x z t) (flags s g x z)

def exam (y : Fin s.width → E) (w : Exam s Ω) :=
  output s y (fun i j => g (y i) (w i j))

def tail (ξ : ℕ → Ω) : Exam s Ω :=
  blocks s.test (fun j => ξ (s.train * s.rounds + j))

lemma fit_eval (ξ : ℕ → Ω) :
    let z := blocks s.train ξ
    let r := sampledEval g ξ (fit s x) 0
    ∀ t : Fin s.rounds, r.1.path t = point s g x z t ∧ r.2 t = flags s g x z t := by
  let body := fun a : Trajectory E × (ℕ → Bool) =>
    (samplePlan a.1.point s.train).map (record s a)
  let init : Trajectory E × (ℕ → Bool) := (⟨x, 0, fun _ => x⟩, fun _ => false)
  let r := fun n => stepIter g ξ body n init 0
  let z := blocks s.train ξ
  have hs (n : ℕ) : r (n + 1) = record s (r n)
      (fun i => g (r n).1.point (z n i)) := by
    unfold r
    rw [stepIter_succ]
    simp only [body, sampledEval_map, sampledEval_samplePlan, z, blocks, zero_add, mul_comm s.train]
  have h (n : ℕ) : (r n).1.point = point s g x z n ∧ (r n).1.time = n ∧
      ∀ t < n, (r n).1.path t = point s g x z t ∧
        (r n).2 t = decide (‖value s g x z t‖ ≤ s.ε / 4) := by
    induction n with
    | zero => exact ⟨rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · simp only [record, h₁]
        rfl
      · simp only [record, h₂]
      · intro t ht
        simp only [record, h₂]
        by_cases he : t = n
        · subst t
          simp only [Function.update_self, h₁]
          simp only [true_and]
          rfl
        · simp only [Function.update_of_ne he]
          exact h₃ t (by omega)
  dsimp only
  intro t
  unfold fit
  rw [sampledEval_stepRepeat]
  exact (h s.rounds).2.2 t t.isLt

lemma plan_eval (ξ : ℕ → Ω) (τ : s.Seed) :
    sampledEval g ξ (plan s x τ) 0 =
      exam s g (pool s g x (blocks s.train ξ) τ) (tail s ξ) := by
  let z := sampledEval g ξ (fit s x) 0
  have he : shortlist s τ (fun i => z.1.path i) (fun i => z.2 i) =
      pool s g x (blocks s.train ξ) τ := by
    rw [show (fun i : Fin s.rounds => z.1.path i) =
        fun i : Fin s.rounds => point s g x (blocks s.train ξ) i from
          funext fun i => (fit_eval s g x ξ i).1,
      show (fun i : Fin s.rounds => z.2 i) = flags s g x (blocks s.train ξ) from
          funext fun i => (fit_eval s g x ξ i).2]
    rfl
  unfold z at he
  unfold plan
  erw [sampledEval_bind]
  simp only [sampledEval_map, sampledEval_collectPlans,
    sampledEval_samplePlan, he, exam, tail, blocks, zero_add, add_assoc, mul_comm s.test]

end LongTails.Proofs.StrongGrowthExecution
