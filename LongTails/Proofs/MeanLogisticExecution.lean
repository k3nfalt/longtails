import Mathlib.MeasureTheory.Integral.Prod
import LongTails.Setups.SeparableLogisticLossGDExpectation
import LongTails.Proofs.Execution

open LongTails.Setups.SeparableLogisticLossGDExpectation
open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

lemma sep (I : Instance p) (gp : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ/2 ≤ ⟪u, I.val i⟫ := by
  let e : Point p := EuclideanSpace.single 0 1
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, by simp [e]⟩⟩
  have h : p.γ/2 < margin I.val := by rw [I.property.1]; linarith
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
  exact ⟨u.val, u.property, fun i => hu.le.trans (ciInf_le (Finite.bddBelow_range _) i)⟩

lemma row_bound (I : Instance p) (i : Fin p.n) : ‖I.val i‖ ≤ p.R :=
  (le_ciSup (Finite.bddAbove_range _) i).trans_eq I.property.2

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

def risk (x : Rows p) (K : ℕ) (s : Seed p) := loss x ((stopped x s.1.val)^[K] s.2)

lemma measurable_risk (x : Rows p) (K : ℕ) : Measurable (risk x K) := by
  have l : Continuous (loss x) := by unfold loss; fun_prop (disch := intros; positivity)
  have g : Continuous (gradient x) := by unfold gradient; fun_prop
  have s (k : ℕ) : Measurable (fun z : Seed p => (stopped x z.1.val)^[k] z.2) := by
    induction k with
    | zero => exact measurable_snd
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact Measurable.ite (measurableSet_le (l.measurable.comp ih) measurable_const) ih
        (ih.sub ((measurable_subtype_coe.comp measurable_fst).smul (g.measurable.comp ih)))
  exact l.measurable.comp (s K)

lemma failure_measurable (x : Rows p) (K : ℕ) : MeasurableSet (failure x K) :=
  measurableSet_lt measurable_const (measurable_risk x K)

lemma loss_nonneg (x : Rows p) (w : Point p) : 0 ≤ loss x w :=
  div_nonneg (Finset.sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)) (by positivity)

lemma run (x : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p x O)
    (b : Fin 1 → ℕ) :
    ∀ (s : Seed p) (ξ : (k : ℕ) → O.Seed k),
      execute O (gd p P) b s ξ = (stopped x.val s.1.val)^[b 0] s.2 := by
  classical
  let F := fun s : Seed p => (s.1, if (answer x.val s.2).2 then s.2 else step x.val s.1.val s.2)
  have it (s : Seed p) (k : ℕ) : F^[k] s = (s.1, (stopped x.val s.1.val)^[k] s.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [F, answer, stopped]
  intro s ξ
  have eb : b = fun _ => b 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [eb]
  refine (execute_eq_of_answer_eq O (answer x.val) (fun h q ω => hO h (0,q) ω) (gd p P) (b 0) s ξ).trans ?_
  refine (execute_iterate (answer x.val) (gd p P) (b 0) s).trans ?_
  exact congrArg Prod.snd (it s (b 0))

lemma first_ok {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → ℝ}
    (hf : Measurable f) (e : ℝ) :
    (Integrable (fun z : X × Y => f z.1) (μ.prod ν) ∧
      (∫ z, f z.1 ∂μ.prod ν) ≤ e) ↔ Integrable f μ ∧ (∫ s, f s ∂μ) ≤ e := by
  have mp : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have h := integral_map (μ := μ.prod ν) (f := f)
    measurable_fst.aemeasurable hf.aestronglyMeasurable
  rw [mp.map_eq] at h
  exact and_congr (mp.integrable_comp hf.aestronglyMeasurable) (by rw [h])

lemma risk_run (x : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p x O)
    (b : Fin 1 → ℕ) :
    let A := gd p P
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    spec.successful p x out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ ↔
      Integrable (risk x.val (b 0)) (P : Measure _) ∧
      (∫ s, risk x.val (b 0) s ∂(P : Measure _)) ≤ p.ε := by
  let ν := (P : Measure (Seed p)).prod (O.law : Measure ((k : ℕ) → O.Seed k))
  let f := fun s : Seed p × ((k : ℕ) → O.Seed k) => loss x.val (execute O (gd p P) b s.1 s.2)
  have e : f = fun s => risk x.val (b 0) s.1 := by
    funext s
    unfold f
    rw [run x P O hO b]
    rfl
  change (Integrable f ν ∧ (∫ s, f s ∂ν) ≤ p.ε) ↔ _
  rw [e]
  exact first_ok (P : Measure (Seed p)) (O.law : Measure ((k : ℕ) → O.Seed k))
    (measurable_risk _ _) _

lemma failure_run (δ : ℝ) (I : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p I O)
    (b : Fin 1 → ℕ) :
    let A := gd p P
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    ((A.law : Measure _).prod (O.law : Measure _)) {ω | p.ε < loss I.val (out ω)} <
      ENNReal.ofReal δ ↔
      (P : Measure (Seed p)) (failure I.val (b 0)) < ENNReal.ofReal δ := by
  have es : {s : Seed p × ((k : ℕ) → O.Seed k) |
      p.ε < loss I.val (execute O (gd p P) b s.1 s.2)} =
      failure I.val (b 0) ×ˢ Set.univ := by ext; simp [run I P O hO b, failure, miss]
  change ((P : Measure (Seed p)).prod (O.law : Measure ((k : ℕ) → O.Seed k)))
    {s | p.ε < loss I.val (execute O (gd p P) b s.1 s.2)} < ENNReal.ofReal δ ↔ _
  rw [es, Measure.prod_prod, measure_univ, mul_one]

end

end LongTails.Proofs.MeanLogistic
