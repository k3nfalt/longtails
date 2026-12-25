import LongTails.Setups.CorruptedValuePrecision
import LongTails.Proofs.CorruptedFirstOrderLowerBound
import LongTails.Proofs.StationarityPulseOracle

open MeasureTheory OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision
open LongTails.Proofs.CorruptedFirstOrderAveraging LongTails.Proofs.StationaritySearch

namespace LongTails.Proofs.PrecisionMask

noncomputable section
open Classical

variable {d M : ℕ}

abbrev History (d : ℕ) := List ((Fin 1 × Space d) × (ℝ × Space d))

abbrev mask (p : Params) (f : Space p.d → ℝ) (v : ℝ × Space p.d) :
    Oracle (Space p.d) (ℝ × Space p.d) where
  answer h q _ :=
    if errors (accurate p f (gradient f)) (h ++ [(q, v)]) ≤ p.k then v
    else (f q.2, gradient f q.2)

lemma limited (p : Params) (hη : 0 ≤ p.η) (f : Space p.d → ℝ) (v : ℝ × Space p.d)
    (h : History p.d) (hh : Reachable (mask p f v) h) :
    errors (accurate p f (gradient f)) h ≤ p.k := by
  induction hh with
  | nil => simp [errors]
  | @snoc h _ q z ih =>
    have hc : accurate p f (gradient f) q.2 (f q.2, gradient f q.2) := by
      simp [accurate, hη]
    simp only
    split
    · assumption
    · simpa [errors, hc] using ih

abbrev Solver (d : ℕ) := Algorithm (Space d) (ℝ × Space d) (Space d)

def replay (A : Solver d) (v : ℝ × Space d) (z : A.Seed) (n : ℕ) :=
  (fun s : A.State × History d =>
    (A.update s.1 v, s.2 ++ [(A.query s.1, v)]))^[n] (A.initial z, [])

lemma replay_succ (A : Solver d) (v : ℝ × Space d) (z : A.Seed) (n : ℕ) :
    replay A v z (n + 1) = (A.update (replay A v z n).1 v,
      (replay A v z n).2 ++ [(A.query (replay A v z n).1, v)]) :=
  Function.iterate_succ_apply' _ _ _

lemma follows (p : Params) (f : Space p.d → ℝ) (v : ℝ × Space p.d)
    (A : Solver p.d) (z : A.Seed) (ξ : ℕ → Unit) (n : ℕ)
    (h : errors (accurate p f (gradient f)) (replay A v z n).2 ≤ p.k) :
    execute (mask p f v) A (fun _ => n) z ξ = A.output (replay A v z n).1 := by
  let O := mask p f v
  let step := fun s : A.State × History p.d =>
    let q := A.query s.1
    let r := O.answer s.2 q (ξ s.2.length)
    (A.update s.1 r, s.2 ++ [(q, r)])
  suffices step^[n] (A.initial z, []) = replay A v z n by
    rw [execute_indexed]
    exact congrArg (fun s : A.State × History p.d => A.output s.1) this
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replay_succ] at h ⊢
    have hn : errors (accurate p f (gradient f)) (replay A v z n).2 ≤ p.k := by
      simp only [errors, List.filter_append, List.length_append] at h ⊢
      omega
    rw [Function.iterate_succ_apply', ih hn]
    simp only [step, O, ite_eq_left h]

lemma count (p : Params) (f : Fin M → Space p.d → ℝ) (v : ℝ × Space p.d)
    (hu : ∀ i j x, ¬ accurate p (f i) (gradient (f i)) x v →
      ¬ accurate p (f j) (gradient (f j)) x v → i = j)
    (A : Solver p.d) (z : A.Seed) (n : ℕ) :
    (∑ i, (errors (accurate p (f i) (gradient (f i))) (replay A v z n).2 : ℝ)) ≤ n := by
  induction n with
  | zero => simp [errors, replay]
  | succ n ih =>
    rw [replay_succ]
    have hh := exclusive (fun i x => ¬ accurate p (f i) (gradient (f i)) x v) hu
      (A.query (replay A v z n).1).2
    simp only [errors, List.filter_append, List.length_append, Nat.cast_add,
      Nat.cast_one, Finset.sum_add_distrib] at ih ⊢
    apply add_le_add ih
    simpa [List.filter_cons, apply_ite List.length] using hh

lemma hidden (p : Params) (f : Fin M → Space p.d → ℝ) (v : ℝ × Space p.d)
    (hu : ∀ i j x, ¬ accurate p (f i) (gradient (f i)) x v →
      ¬ accurate p (f j) (gradient (f j)) x v → i = j)
    (hv : p.ε < ‖v.2‖) (A : Solver p.d) (n : ℕ) (hm : 4 ≤ M)
    (hn : 4 * (n : ℝ) ≤ M * (p.k : ℝ)) :
    ∃ i, ¬ spec.successful p (f i) (fun z : A.Seed × (ℕ → Unit) =>
      execute (mask p (f i) v) A (fun _ => n) z.1 z.2)
      ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩ := by
  let B (i : Fin M) := {z : A.Seed × (ℕ → Unit) |
    p.ε < ‖gradient (f i) (execute (mask p (f i) v) A (fun _ => n) z.1 z.2)‖}
  let Q : Measure (ℕ → Unit) := Measure.dirac (fun _ => ())
  let P : Measure (A.Seed × (ℕ → Unit)) := (A.law : Measure _).prod Q
  have : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure (Measure.dirac (fun _ : ℕ => ())))
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod Q))
  have hw (z : A.Seed × (ℕ → Unit)) :
      (Fintype.card (Fin M) : ℝ) / 2 ≤ ∑ i, if z ∈ B i then (1 : ℝ) else 0 := by
    let x := A.output (replay A v z.1 n).1
    let D (i : Fin M) := ¬ accurate p (f i) (gradient (f i)) x v
    let C (i : Fin M) := errors (accurate p (f i) (gradient (f i))) (replay A v z.1 n).2
    have hh : (∑ i, if D i then (1 : ℝ) else 0) ≤ 1 :=
      exclusive (fun i y => ¬ accurate p (f i) (gradient (f i)) y v) hu x
    have hc : (∑ i, (C i : ℝ)) ≤ n := count p f v hu A z.1 n
    have hpoint (i : Fin M) :
        (p.k : ℝ) + 1 ≤ (C i : ℝ) + ((p.k : ℝ) + 1) *
          ((if D i then 1 else 0) + (if z ∈ B i then 1 else 0)) := by
      by_cases h : C i ≤ p.k
      · by_cases hd : D i
        · rw [ite_eq_left hd]; split <;> linarith [Nat.cast_nonneg (α := ℝ) (C i)]
        have ha : accurate p (f i) (gradient (f i)) x v := not_not.mp hd
        have hb : z ∈ B i := by
          change p.ε < ‖gradient (f i) (execute (mask p (f i) v) A (fun _ => n) z.1 z.2)‖
          rw [follows p _ _ _ _ _ _ h]
          change p.ε < ‖gradient (f i) x‖
          rw [← ha.2]
          exact hv
        rw [ite_eq_right hd, ite_eq_left hb]
        linarith [Nat.cast_nonneg (α := ℝ) (C i)]
      · have : (p.k : ℝ) + 1 ≤ C i := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
        split <;> split <;> linarith [Nat.cast_nonneg (α := ℝ) p.k]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hs ⊢
    have hm' : (4 : ℝ) ≤ M := by exact_mod_cast hm
    have hk := Nat.cast_nonneg (α := ℝ) p.k
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < p.k + 1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ p.k + 1 by positivity)]
  obtain ⟨i, hi⟩ := some_bad_set P B (by simp; omega) hw
  exact ⟨i, fun hs => (not_lt_of_ge (hs.trans p.failure.property.2)) hi⟩

end

end LongTails.Proofs.PrecisionMask
