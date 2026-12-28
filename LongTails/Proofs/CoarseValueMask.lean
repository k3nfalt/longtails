import LongTails.Setups.CoarseValueStationarity
import LongTails.Proofs.CorruptedFirstOrderLowerBound

open MeasureTheory OracleTemplate
open LongTails.Setups.CoarseValueStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Reachable errors Space)
open LongTails.Proofs.CorruptedFirstOrderChain (Method)
open LongTails.Proofs.CorruptedFirstOrderAveraging

namespace LongTails.Proofs.CoarseValueMask

noncomputable section

open Classical

variable {p : Params} {M : ℕ}

abbrev History (p : Params) := List ((Fin 1 × Space p.d) × (ℝ × Space p.d))

def count (hit : Space p.d → Prop) (h : History p) :=
  (h.filter fun e => decide (hit e.1.2)).length

def mask (p : Params) (f : Space p.d → ℝ) (r : ℝ × Space p.d)
    (hit : Space p.d → Prop) : Oracle (Space p.d) (ℝ × Space p.d) where
  answer h q _ :=
    if count (p := p) hit (h ++ [(q, r)]) ≤ p.k then r else (f q.2, gradient f q.2)

lemma safe (f : Space p.d → ℝ) (r : ℝ × Space p.d) (hit : Space p.d → Prop)
    (hη : 0 ≤ p.η) (hr : ∀ x, ¬hit x → accurate p f (gradient f) x r)
    (h : History p) (hh : Reachable (mask p f r hit) h) :
    errors (accurate p f (gradient f)) h ≤ p.k := by
  suffices errors (accurate p f (gradient f)) h ≤ min p.k (count (p := p) hit h) from
    this.trans (min_le_left _ _)
  induction hh with
  | nil => simp [errors]
  | @snoc h hh q z ih =>
    change errors _ (h ++ [(q, if count (p := p) hit (h ++ [(q, r)]) ≤ p.k then r else _)]) ≤ _
    have hc : accurate p f (gradient f) q.2 (f q.2, gradient f q.2) :=
      ⟨by simpa only [sub_self, abs_zero] using hη, rfl⟩
    by_cases hv : hit q.2
    · by_cases hb : accurate p f (gradient f) q.2 r <;>
        simp [count, errors, hv, List.filter_append] at ih ⊢ <;>
        split <;> simp [hb, hc] <;> omega
    · simp [count, errors, hv, List.filter_append] at ih ⊢
      split <;> simp [hr _ hv, hc] <;> omega

variable (p) (A : Method p.d) (r : ℝ × Space p.d)

def trace (s : A.Seed) (n : ℕ) : A.State × History p :=
  (fun z : A.State × History p => (A.update z.1 r, z.2 ++ [(A.query z.1, r)]))^[n]
    (A.initial s, [])

lemma replay (f : Space p.d → ℝ) (hit : Space p.d → Prop) (s : A.Seed)
    (ξ : ℕ → Unit) (n : ℕ) (hn : count (p := p) hit (trace p A r s n).2 ≤ p.k) :
    execute (mask p f r hit) A (fun _ => n) s ξ = A.output (trace p A r s n).1 := by
  erw [execute_indexed]
  apply congrArg A.output
  apply congrArg Prod.fst
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : trace p A r s (n + 1) =
        (A.update (trace p A r s n).1 r, (trace p A r s n).2 ++ [(A.query (trace p A r s n).1, r)]) :=
      Function.iterate_succ_apply' _ _ _
    rw [he] at hn ⊢
    have hn' : count (p := p) hit (trace p A r s n).2 ≤ p.k := by
      simp only [count, List.filter_append, List.length_append] at hn ⊢
      omega
    rw [Function.iterate_succ_apply', ih hn']
    simp only [mask, ite_eq_left hn]

lemma one_hit (hit : Fin M → Space p.d → Prop)
    (hu : ∀ i j x, hit i x → hit j x → i = j) (x : Space p.d) :
    (∑ i, if hit i x then 1 else 0 : ℕ) ≤ 1 := by
  by_cases h : ∃ j, hit j x
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (hu i j x h hj))
    · simp
  · push Not at h
    simp [h]

lemma total (hit : Fin M → Space p.d → Prop)
    (hu : ∀ i j x, hit i x → hit j x → i = j) (s : A.Seed) (n : ℕ) :
    (∑ i, count (p := p) (hit i) (trace p A r s n).2) ≤ n := by
  induction n with
  | zero => simp [trace, count]
  | succ n ih =>
    let z := trace p A r s n
    have he : trace p A r s (n + 1) = (A.update z.1 r, z.2 ++ [(A.query z.1, r)]) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    have he' (i : Fin M) : count (p := p) (hit i) (z.2 ++ [(A.query z.1, r)]) =
        count (p := p) (hit i) z.2 + if hit i (A.query z.1).2 then 1 else 0 := by
      by_cases h : hit i (A.query z.1).2 <;> simp [count, List.filter_append, h]
    simp only [he', Finset.sum_add_distrib]
    exact Nat.add_le_add ih (one_hit p hit hu _)

lemma failure (hit : Fin M → Space p.d → Prop)
    (hu : ∀ i j x, hit i x → hit j x → i = j)
    (f : Fin M → Space p.d → ℝ) (hout : ∀ i x, ¬hit i x → p.ε < ‖gradient (f i) x‖)
    (n : ℕ) (hm : 4 ≤ M) (hn : 4 * n ≤ M * (p.k + 1)) :
    ∃ i, ¬spec.successful p (f i) (fun z : A.Seed × (ℕ → Unit) =>
      execute (mask p (f i) r (hit i)) A (fun _ => n) z.1 z.2)
      ⟨(A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩ := by
  let P := (A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ()))
  let B (i : Fin M) := {z : A.Seed × (ℕ → Unit) |
    p.ε < ‖gradient (f i) (execute (mask p (f i) r (hit i)) A (fun _ => n) z.1 z.2)‖}
  have h (z : A.Seed × (ℕ → Unit)) :
      (Fintype.card (Fin M) : ℝ) / 2 ≤ ∑ i, if z ∈ B i then (1 : ℝ) else 0 := by
    let x := A.output (trace p A r z.1 n).1
    let visits := fun i => count (p := p) (hit i) (trace p A r z.1 n).2
    have hi (i : Fin M) : p.k + 1 ≤ visits i +
        (p.k + 1) * (if hit i x then 1 else 0) + (p.k + 1) * (if z ∈ B i then 1 else 0) := by
      by_cases hh : hit i x
      · rw [ite_eq_left hh, mul_one]
        omega
      by_cases hv : visits i ≤ p.k
      · have hz : z ∈ B i := by
          change p.ε < ‖gradient (f i) (execute (mask p (f i) r (hit i)) A (fun _ => n) z.1 z.2)‖
          erw [replay p A r _ _ _ _ _ hv]
          exact hout i x hh
        rw [ite_eq_left hz, mul_one]
        omega
      · omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have hv : ∑ i, visits i ≤ n := total p A r hit hu z.1 n
    have hh := Nat.mul_le_mul_left (p.k + 1) (one_hit p hit hu x)
    have hk := Nat.mul_le_mul_right (p.k + 1) hm
    have he : M ≤ 2 * ∑ i, if z ∈ B i then 1 else 0 := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.k)
      nlinarith
    rw [Fintype.card_fin, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast he
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ()))))
  obtain ⟨i, hi⟩ := some_bad_set P B (by simp; omega) h
  exact ⟨i, fun hh => (not_lt_of_ge (hh.trans p.failure.property.2)) hi⟩

end

end LongTails.Proofs.CoarseValueMask
