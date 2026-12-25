import LongTails.Setups.ValuePrecisionStationarity
import LongTails.Proofs.CorruptedFirstOrderLowerBound
import LongTails.Proofs.StationarityPulseOracle

open MeasureTheory OracleTemplate
open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Proofs.CorruptedFirstOrderChain LongTails.Proofs.CorruptedFirstOrderAveraging

namespace LongTails.Proofs.ValuePrecisionSearch

open Classical
noncomputable section

abbrev Trace (d : ℕ) := List ((Fin 1 × Space d) × (ℝ × Space d))

variable (p : Params) (f : Space p.d → ℝ) (v : Space p.d)

def faults (h : Trace p.d) := errors (accurate p f (gradient f)) h

lemma append_faults (h : Trace p.d) (q : Fin 1 × Space p.d) (r : ℝ × Space p.d) :
    faults p f (h ++ [(q,r)]) = faults p f h +
      if accurate p f (gradient f) q.2 r then 0 else 1 := by
  by_cases hc : accurate p f (gradient f) q.2 r <;> simp [faults, errors, hc]

def hide : Oracle (Space p.d) (ℝ × Space p.d) where
  answer h q _ := if faults p f h < p.k then (0,v) else (0,gradient f q.2)

lemma hide_budget (hv : ∀ x, |f x| ≤ p.η) (h : Trace p.d) (hh : Reachable (hide p f v) h) :
    faults p f h ≤ p.k := by
  induction hh with
  | nil => simp [faults, errors]
  | @snoc h hh q z ih =>
    rw [append_faults]
    by_cases ht : faults p f h < p.k
    · split <;> omega
    · have hc : accurate p f (gradient f) q.2 ((hide p f v).answer h q z) := by
        simp [hide, ht, accurate, hv]
      rw [ite_eq_left hc, add_zero]
      exact ih

variable (A : Method p.d) (s : A.Seed)

def path (n : ℕ) : A.State × Trace p.d :=
  (fun z : A.State × Trace p.d =>
    (A.update z.1 (0,v), z.2 ++ [(A.query z.1, (0,v))]))^[n] (A.initial s, [])

lemma path_next (n : ℕ) : path p v A s (n+1) =
    (A.update (path p v A s n).1 (0,v),
      (path p v A s n).2 ++ [(A.query (path p v A s n).1, (0,v))]) := by
  unfold path
  rw [Function.iterate_succ_apply']

lemma simulate (n : ℕ) (hn : faults p f (path p v A s n).2 ≤ p.k)
    (ξ : ℕ → Unit) :
    execute (hide p f v) A (fun _ => n) s ξ = A.output (path p v A s n).1 := by
  erw [execute_indexed (hide p f v) A n s ξ]
  apply congrArg (fun z : A.State × Trace p.d => A.output z.1)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path_next] at hn ⊢
    simp only [append_faults] at hn
    rw [Function.iterate_succ_apply', ih (by omega)]
    let q := A.query (path p v A s n).1
    have hr : (hide p f v).answer (path p v A s n).2 q (ξ (path p v A s n).2.length) = (0,v) := by
      simp only [hide]
      split
      · rfl
      · split at hn
        · rename_i hc
          exact Prod.ext rfl hc.2.symm
        · omega
    simp only [q] at hr
    simp only [hr]

variable {M : ℕ} (F : Fin M → Space p.d → ℝ)

lemma count (n : ℕ)
    (hu : ∀ i j x, gradient (F i) x ≠ v → gradient (F j) x ≠ v → i = j)
    (hv : ∀ i x, |F i x| ≤ p.η) :
    ∑ i, (faults p (F i) (path p v A s n).2 : ℝ) ≤ n := by
  induction n with
  | zero => simp [path, faults, errors]
  | succ n ih =>
    rw [path_next]
    simp only [append_faults, Nat.cast_add, Nat.cast_one, Nat.cast_ite, Nat.cast_zero,
      Finset.sum_add_distrib]
    apply add_le_add ih
    let x := (A.query (path p v A s n).1).2
    convert StationaritySearch.exclusive (fun i y => gradient (F i) y ≠ v) hu x using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : gradient (F i) x = v
    · simp [accurate, hv, x] at h ⊢
      simp [h]
    · simp only [x] at h
      simp [accurate, hv, h, Ne.symm h, x]

lemma search (n : ℕ) (hm : 4 ≤ M) (hn : 4 * n ≤ M * p.k)
    (hu : ∀ i j x, gradient (F i) x ≠ v → gradient (F j) x ≠ v → i = j)
    (hv : ∀ i x, |F i x| ≤ p.η) (he : p.ε < ‖v‖) :
    ∃ i, ¬spec.successful p (F i)
      (fun z : A.Seed × (ℕ → Unit) => execute (hide p (F i) v) A (fun _ => n) z.1 z.2)
      ⟨(A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩ := by
  let B (i : Fin M) := {z : A.Seed × (ℕ → Unit) |
    p.ε < ‖gradient (F i) (execute (hide p (F i) v) A (fun _ => n) z.1 z.2)‖}
  let P := (A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ()))
  suffices h : ∀ z, (Fintype.card (Fin M) : ℝ) / 2 ≤ ∑ i, if z ∈ B i then (1 : ℝ) else 0 by
    obtain ⟨i, hi⟩ := some_bad_set P B (by simp; omega) h
    exact ⟨i, fun hs => (not_lt_of_ge (hs.trans p.failure.property.2)) hi⟩
  intro z
  let t := path p v A z.1 n
  let a (i : Fin M) := (faults p (F i) t.2 : ℝ)
  let b (i : Fin M) := if gradient (F i) (A.output t.1) ≠ v then (1 : ℝ) else 0
  have ha : ∑ i, a i ≤ n := count p v A z.1 F n hu hv
  have hb : ∑ i, b i ≤ 1 := StationaritySearch.exclusive (fun i y => gradient (F i) y ≠ v) hu _
  let K := (p.k : ℝ) + 1
  have hk : 0 < K := by unfold K; positivity
  have h (i : Fin M) : K ≤ a i + K * b i + K * (if z ∈ B i then 1 else 0) := by
    have ha' : 0 ≤ a i := by unfold a; positivity
    have hb' : 0 ≤ b i := by unfold b; split <;> norm_num
    by_cases h : faults p (F i) t.2 ≤ p.k
    · unfold b
      split
      · split <;> linarith
      · rename_i hc
        have hz : z ∈ B i := by
          change p.ε < ‖gradient (F i) (execute (hide p (F i) v) A (fun _ => n) z.1 z.2)‖
          rw [simulate p (F i) v A z.1 n h z.2]
          change p.ε < ‖gradient (F i) (A.output t.1)‖
          rw [not_ne_iff.mp hc]
          exact he
        rw [ite_eq_left hz]
        linarith
    · have hh : K ≤ a i := by unfold K a; exact_mod_cast Nat.lt_of_not_ge h
      split <;> linarith [mul_nonneg hk.le hb']
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Fintype.card_fin]
  have hm' : (4 : ℝ) ≤ M := by exact_mod_cast hm
  have hn' : 4 * (n : ℝ) ≤ M * K := by
    have : 4 * (n : ℝ) ≤ M * (p.k : ℝ) := by exact_mod_cast hn
    unfold K
    nlinarith
  apply le_of_mul_le_mul_left _ hk
  linarith [mul_le_mul_of_nonneg_left hb hk.le, mul_le_mul_of_nonneg_right hm' hk.le]

end
end LongTails.Proofs.ValuePrecisionSearch
