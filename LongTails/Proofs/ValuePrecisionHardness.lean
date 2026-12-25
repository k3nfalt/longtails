import LongTails.Proofs.ValuePrecisionSearch

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Proofs.CorruptedFirstOrderChain LongTails.Proofs.CorruptedFirstOrderAveraging

namespace LongTails.Proofs.ValuePrecisionHardness

open Classical ValuePrecisionSearch StationarityPulse StationarityPulseOracle
open HighProbabilityTwoPointFailure (unitVector unitVector_norm)

def Hard (p : Params) (A : Method p.d) (N : ℕ) :=
  ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (ℝ × Space p.d)),
    spec.admissible p f O ∧ ¬spec.successful p f (fun z : A.Seed × ((j : ℕ) → O.Seed j) =>
      execute O A (fun _ => N) z.1 z.2) ⟨(A.law : Measure A.Seed).prod (O.law : Measure _), inferInstance⟩

lemma phases (p : Params) (hp : spec.valid p) (A : Method p.d) (N M : ℕ)
    (hm : 4 ≤ M) (hn : 4 * N ≤ M * p.k)
    (hs : M ≤ Real.sqrt (p.L * min p.η p.Δ) / (16 * p.ε)) : Hard p A N := by
  obtain ⟨hη,hL,he,hreg,hd⟩ := hp
  change 0 < p.L at hL
  change 0 < p.ε at he
  let D := min p.η p.Δ
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hM' : 0 < (M : ℝ) := by linarith
  have hsize : (16 * M * p.ε) ^ 2 ≤ p.L * D := by
    apply Real.le_sqrt (by positivity) (by
      unfold D
      have : 0 < p.Δ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hreg) hL.le
      positivity) |>.mp
    rw [le_div_iff₀ (by positivity)] at hs
    unfold D
    linarith
  have hD : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hsize) hL.le
  let P := D / (16 * p.ε)
  let H := 8 * M * p.ε
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := by unfold H; positivity
  have hsm : 2 * M * H ≤ p.L * P := by
    unfold P H
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  have hgap : 2 * (P * H * (1 / M)) = D := by unfold P H; field_simp; ring
  have hd0 : 0 < p.d := lt_of_lt_of_le (by positivity) hd
  let e := unitVector p.d hd0
  have hE : ‖e‖ = 1 := unitVector_norm _ _
  let F : Fin M → Space p.d → ℝ := loss P H e
  let v := (H * mass M) • e
  have hv : ∀ i x, |F i x| ≤ p.η := by
    intro i x
    apply (loss_bound hP hH e hM i x).trans
    linarith [show D ≤ p.η from min_le_left _ _]
  have hbig : p.ε < ‖v‖ := by
    unfold v
    rw [norm_smul, hE, mul_one, Real.norm_eq_abs]
    apply lt_of_lt_of_le _ (le_abs_self _)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (mass_lower hM) hH.le)
    unfold H
    field_simp
    linarith
  have hu (i j : Fin M) (x : Space p.d) (hi : gradient (F i) x ≠ v)
      (hj : gradient (F j) x ≠ v) : i = j := by
    apply signal_unique i j (⟪e,x⟫ / P)
    · intro h
      exact hi (by simp [F, loss_eq hP H e hM, field, h, v])
    · intro h
      exact hj (by simp [F, loss_eq hP H e hM, field, h, v])
  obtain ⟨i,hi⟩ := search p v A F N hm hn hu hv hbig
  refine ⟨F i, hide p (F i) v, ⟨?_, ?_, ?_, gradient (F i), ?_, hide_budget p _ v (hv i)⟩, hi⟩
  · intro x
    unfold F
    rw [loss_eq hP H e hM]
    exact loss_grad hP H e hM i x
  · intro x y
    simp only [F, loss_eq hP H e hM]
    exact field_lip hP hH hE hM hsm i x y
  · refine ⟨-(P * H * (1 / M)), fun x => (abs_le.mp (loss_bound hP hH e hM i x)).1, ?_⟩
    unfold F
    linarith [(abs_le.mp (loss_bound hP hH e hM i p.x0)).2, show D ≤ p.Δ from min_le_right _ _]
  · intro x
    rw [sub_self, norm_zero]
    positivity

open AbcHardOracle FiniteSumNondualLowerAveraging FiniteSumNondualLowerBound
open CorruptedFirstOrderDelay CorruptedFirstOrderHiding

lemma delayed (q : Params) (hq : spec.valid q) (A : Method q.d) (N : ℕ)
    (hN : N ≤ q.k + ⌊q.L * q.Δ / (2 ^ 25 * q.ε ^ 2)⌋₊) : Hard q A N := by
  let p := q.toBase
  have hp : Setups.HighDimensionalCorruptedFirstOrderNonconvex.spec.valid p := hq.2
  have hη := hq.1
  change N ≤ p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊ at hN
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
  let S := scale p hp.1 hp.2.1
  let f (w : W) := objective S (coordinateEmbedding w) p.x0
  let B (w : W) := {z : A.Seed × (ℕ → Unit) |
    p.ε < ‖gradient (f w) (execute (oracle m (f w)) A (fun _ => N) z.1 z.2)‖}
  let Q : Measure (ℕ → Unit) := Measure.dirac (fun _ => ())
  let P : Measure (A.Seed × (ℕ → Unit)) := (A.law : Measure A.Seed).prod Q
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
        have hratio : S.a / S.lam = 60 * p.ε := scale_ratio p hp.1 hp.2.1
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
  obtain ⟨hg,hl,hgap,_⟩ := instance_admissible p hp m n (min_le_right N p.k) hn (coordinateEmbedding w)
  refine ⟨f w, oracle m (f w), ⟨hg, hl, hgap, gradient (f w), ?_, ?_⟩, ?_⟩
  · intro x
    rw [sub_self, norm_zero]
    exact div_nonneg hp.2.1.le (by norm_num)
  · intro h hh
    suffices faults q (f w) h ≤ m from this.trans (min_le_right _ _)
    induction hh with
    | nil => simp [faults, errors]
    | @snoc h hh u z ih =>
      by_cases hlt : h.length < m
      · exact (List.length_filter_le _ _).trans (by simp; omega)
      · rw [append_faults, ite_eq_left, add_zero]
        · exact ih
        · simp [oracle, hlt, accurate, hη]
  intro hs
  exact (not_lt_of_ge (hs.trans p.failure.property.2)) hw


lemma hardness (p : Params) (hp : spec.valid p) (A : Method p.d) (N : ℕ)
    (hn : N ≤ ⌊max (p.k + p.L * p.Δ / (2 ^ 25 * p.ε ^ 2))
      (p.k * Real.sqrt (p.L * min p.η p.Δ) / (128 * p.ε))⌋₊) : Hard p A N := by
  have he : 0 < p.ε := hp.2.2.1
  let u := Real.sqrt (p.L * min p.η p.Δ) / (16 * p.ε)
  let M := ⌊u⌋₊
  by_cases h : N ≤ p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊
  · exact delayed p hp A N h
  have hk : (p.k : ℝ) < N := by exact_mod_cast (show p.k < N by omega)
  have hn' := (Nat.le_floor_iff' (show N ≠ 0 by omega)).mp hn
  rcases le_max_iff.mp hn' with ha|ha
  · have hh := Nat.lt_floor_add_one (p.L * p.Δ / (2 ^ 25 * p.ε ^ 2))
    have : (p.k : ℝ) + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊ + 1 ≤ N := by
      exact_mod_cast (show p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊ + 1 ≤ N by omega)
    linarith
  have hu : 8 * (N : ℝ) ≤ p.k * u := by
    unfold u
    field_simp at ha ⊢
    linarith
  have hM : 8 * (N : ℝ) ≤ p.k * ((M:ℝ)+1) :=
    hu.trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one u).le (by positivity))
  have hm : 4 ≤ M := by
    by_contra! hc
    have hc' : (M:ℝ) < 4 := by exact_mod_cast hc
    nlinarith [Nat.cast_nonneg (α := ℝ) p.k]
  have hN : 4 * (N:ℝ) ≤ M * (p.k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p.k]
  exact phases p hp A N M hm (by exact_mod_cast hN) (Nat.floor_le (by positivity))

end LongTails.Proofs.ValuePrecisionHardness
