import LongTails.Setups.RandomStartLogistic
import LongTails.Proofs.Execution

open LongTails.Setups.RandomStartLogistic
open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params}

def step (x : Rows p) (η : ℝ) (w : Point p) := w - η • gradient x w

def stopped (x : Rows p) (η : ℝ) (w : Point p) :=
  if loss x w ≤ p.ε then w else step x η w

def miss (x : Rows p) (η : ℝ) (K : ℕ) : Set (Point p) :=
  {w | p.ε < loss x ((stopped x η)^[K] w)}

lemma hit_iff (x : Rows p) (η : ℝ) (K : ℕ) (w : Point p) :
    w ∉ miss x η K ↔ ∃ j ≤ K, loss x ((step x η)^[j] w) ≤ p.ε := by
  induction K generalizing w with
  | zero => simp [miss]
  | succ K ih =>
    by_cases h : loss x w ≤ p.ε
    · have fix : stopped x η w = w := by simp [stopped, h]
      exact iff_of_true (by simpa only [miss, Set.mem_ofPred_eq,
        Function.iterate_fixed fix, not_lt] using h) ⟨0, Nat.zero_le _, h⟩
    have e : w ∉ miss x η (K+1) ↔ step x η w ∉ miss x η K := by
      simp only [miss, Set.mem_ofPred_eq, Function.iterate_succ_apply,
        show stopped x η w = step x η w by simp [stopped, h]]
    rw [e, ih]
    constructor
    · rintro ⟨j, hj, hv⟩
      exact ⟨j+1, by omega, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨_|j, hj, hv⟩
      · exact (h hv).elim
      exact ⟨j, by omega, by rwa [Function.iterate_succ_apply] at hv⟩

def failure (x : Rows p) (K : ℕ) : Set (Seed p) :=
  {s | s.2 ∈ miss x s.1.val K}

lemma failure_measurable (x : Rows p) (K : ℕ) : MeasurableSet (failure x K) := by
  have l : Continuous (loss x) := by unfold loss; fun_prop (disch := intros; positivity)
  have g : Continuous (gradient x) := by unfold gradient; fun_prop
  have s (k : ℕ) : Measurable (fun z : Seed p => (stopped x z.1.val)^[k] z.2) := by
    induction k with
    | zero => exact measurable_snd
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact Measurable.ite (measurableSet_le (l.measurable.comp ih) measurable_const) ih
        (ih.sub ((measurable_subtype_coe.comp measurable_fst).smul (g.measurable.comp ih)))
  exact measurableSet_lt measurable_const (l.measurable.comp (s K))

lemma run (x : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p x O)
    (b : Fin 1 → ℕ) :
    let A := gd p P
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    spec.successful p x out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ ↔
      (P : Measure _) (failure x.val (b 0)) < ENNReal.ofReal p.δ := by
  classical
  let F := fun s : Seed p => (s.1, if (answer x.val s.2).2 then s.2 else step x.val s.1.val s.2)
  have it (s : Seed p) (k : ℕ) : F^[k] s = (s.1, (stopped x.val s.1.val)^[k] s.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [F, answer, stopped]
  have eq (s : Seed p) (ξ : (k : ℕ) → O.Seed k) :
      execute O (gd p P) b s ξ = (stopped x.val s.1.val)^[b 0] s.2 := by
    have eb : b = fun _ => b 0 := by funext i; rw [Subsingleton.elim i 0]
    rw [eb]
    refine (execute_eq_of_answer_eq O (answer x.val) (fun h q ω => hO h (0,q) ω) (gd p P) (b 0) s ξ).trans ?_
    refine (execute_iterate (answer x.val) (gd p P) (b 0) s).trans ?_
    exact congrArg Prod.snd (it s (b 0))
  have es : {s : Seed p × ((k : ℕ) → O.Seed k) |
      p.ε < loss x.val (execute O (gd p P) b s.1 s.2)} =
      failure x.val (b 0) ×ˢ Set.univ := by ext; simp [eq, failure, miss]
  change ((P : Measure _).prod (O.law : Measure _)) {s : Seed p × ((k : ℕ) → O.Seed k) |
      p.ε < loss x.val (execute O (gd p P) b s.1 s.2)} < _ ↔ _
  rw [es, Measure.prod_prod, measure_univ, mul_one]

end

end LongTails.Proofs.RandomLogistic
