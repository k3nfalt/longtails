import LongTails.Setups.HighDimensionalCoarseValueStationarity
import LongTails.Proofs.CorruptedFirstOrderLowerBound

open LongTails.Setups.CoarseValueStationarity
open MeasureTheory OracleTemplate
open scoped BigOperators ENNReal
open LongTails.Setups.CorruptedFirstOrderNonconvex (Reachable errors Space)
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.FiniteSumNondualLowerAveraging
open LongTails.Proofs.FiniteSumNondualLowerBound LongTails.Proofs.CorruptedFirstOrderChain
open LongTails.Proofs.CorruptedFirstOrderDelay LongTails.Proofs.CorruptedFirstOrderHiding
open LongTails.Proofs.CorruptedFirstOrderAveraging

namespace LongTails.Proofs.CoarseValueChain

open Classical

lemma adversary (p : Params) (hp : Setups.HighDimensionalCoarseValueStationarity.spec.valid p) (A : Method p.d) (N : ℕ)
    (hN : N ≤ p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊) :
    ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (ℝ × Space p.d)),
      Setups.HighDimensionalCoarseValueStationarity.spec.admissible p f O ∧
      ¬Setups.HighDimensionalCoarseValueStationarity.spec.successful p f (fun z : A.Seed × ((j : ℕ) → O.Seed j) =>
        execute O A (fun _ => N) z.1 z.2) ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hη, hp⟩ := hp
  let n := N - p.k
  let m := min N p.k
  let W := CoordinateWords p.d n
  have hn : n ≤ ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊ := by dsimp [n]; omega
  have hnm : n + m = N := by dsimp [n, m]; omega
  have hd : 2 ^ 32 * (n + 1) ^ 4 ≤ p.d := by
    apply le_trans _ hp.2.2.2
    gcongr
  have hnd : n + 1 ≤ p.d := by
    have h1 : n + 1 ≤ (n + 1) ^ 4 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < n + 1) (by decide : 1 ≤ 4))
    omega
  let S := scale p.toParams hp.1 hp.2.1
  let f (w : W) := objective S (coordinateEmbedding w) p.x0
  let B (w : W) := {z : A.Seed × (ℕ → Unit) |
    p.ε < ‖gradient (f w) (execute (oracle m (f w)) A (fun _ => N) z.1 z.2)‖}
  let Q : Measure (ℕ → Unit) := Measure.dirac (fun _ => ())
  let P : Measure (A.Seed × (ℕ → Unit)) := (A.law : Measure _).prod Q
  have hc : 0 < Fintype.card W := coordinateWords_card_pos p.d n hnd
  have hw (z : A.Seed × (ℕ → Unit)) :
      (Fintype.card W : ℝ) / 2 ≤ ∑ w, if z ∈ B w then (1 : ℝ) else 0 := by
    let st := warm A (A.initial z.1) m
    let bad (w : W) := Hit (n := n) A st S p.x0 w.val
    have hbad := few_hits A st S p.x0 hd
    change 8 * (∑ w : W, if bad w then (1 : ℝ) else 0) ≤ Fintype.card W at hbad
    have hpoint (w : W) : 1 ≤ (if bad w then (1 : ℝ) else 0) + (if z ∈ B w then (1 : ℝ) else 0) := by
      by_cases hh : bad w
      · simp [hh]; split <;> norm_num
      · have hl := miss_lower A st S p.x0 w hh
        have hratio : S.a / S.lam = 60 * p.ε := scale_ratio p.toParams hp.1 hp.2.1
        rw [hratio] at hl
        have hε := hp.2.1
        have hz : z ∈ B w := by
          change p.ε < ‖gradient (f w) (execute (oracle m (f w)) A (fun _ => N) z.1 z.2)‖
          rw [← hnm]
          erw [delayed_output m A z.1 p.x0 S (coordinateEmbedding w) z.2, objective_gradient]
          linarith
        simp [hh, hz]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hpoint w)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    linarith
  have : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Measure.dirac (fun _ : ℕ => ())))
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod Q))
  obtain ⟨w, hw⟩ := some_bad_set P B hc hw
  obtain ⟨hg, hl, hgap, _⟩ :=
    instance_admissible p.toParams hp m n (min_le_right _ _) hn (coordinateEmbedding w)
  refine ⟨f w, oracle m (f w), ⟨hg, hl, hgap, gradient (f w), ?_, ?_⟩, ?_⟩
  · intro x
    rw [sub_self, norm_zero]
    exact div_nonneg hp.2.1.le (by norm_num)
  · intro h hh
    apply le_trans (b := m) _ (min_le_right _ _)
    induction hh with
    | nil => simp [errors]
    | @snoc h hh q z ih =>
      change errors _ (h ++ [(q, if h.length < m then (0, 0) else _)]) ≤ _
      by_cases hlt : h.length < m
      · apply (List.length_filter_le _ _).trans
        simp
        omega
      · have hc : accurate p (f w) (gradient (f w)) q.2 (f w q.2, gradient (f w) q.2) :=
          ⟨by simpa only [sub_self, abs_zero] using hη, rfl⟩
        simpa [errors, hlt, hc] using ih
  intro hs
  exact (not_lt_of_ge (hs.trans p.failure.property.2)) hw

end LongTails.Proofs.CoarseValueChain
