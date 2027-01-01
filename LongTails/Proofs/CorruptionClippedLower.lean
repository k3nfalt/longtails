import LongTails.Proofs.CorruptionPulse
import LongTails.Proofs.AbcLowerBound
import LongTails.TemplateLowerBound

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.StationaritySearch

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Proofs.AbcLowerAssembly LongTails.Proofs.AbcLowerParameters
open LongTails.Proofs.HighProbabilityTwoPointFailure (unitVector unitVector_norm)

lemma chain_included (q : Params) (f : Space q.d → ℝ) (O : Oracle (Space q.d) (Space q.d))
    (ho : LongTails.Setups.HighDimensionalAbcNoiseNonconvex.spec.admissible (clean q) f O) :
    spec.admissible {q with k := 0} f O := by
  classical
  obtain ⟨g,p,P,a,s,rfl,hg,hl,ha,_,hΔ,hm,hi,hu,hv,hb⟩ := ho
  refine ⟨g,p,fun i w => w i,a,?_,hg,hl,ha,hΔ,hm,hi,hu,hv,?_⟩
  · refine ⟨s,s.prefix_tail_independent,?_,?_⟩
    · intro n
      change Measurable (fun z : (ℕ → ℝ) × (ℕ → Space q.d) × (ℕ → Space q.d) =>
        g (z.2.1 n) (z.1 (history z.2.1 z.2.2 n).length))
      simp only [history, List.length_map, List.length_range]
      exact hm.comp (show Measurable (fun z : (ℕ → ℝ) × (ℕ → Space q.d) × (ℕ → Space q.d) =>
        (z.2.1 n,z.1 n)) by fun_prop)
    · apply Filter.Eventually.of_forall
      intro (w : ℕ → ℝ) x y n h
      change ∀ i < n, y i = g (x i) ((w : ℕ → ℝ) (history x y i).length) at h
      simp only [history, List.length_map, List.length_range] at h
      unfold changes
      exact le_of_eq (Finset.sum_eq_zero fun i hi => ite_eq_left (h i (Finset.mem_range.mp hi)))
  · intro x
    refine le_trans (hb x) (le_of_eq ?_)
    simp [clean, LongTails.Setups.HighDimensionalAbcNoiseNonconvex.toGeneral]

lemma chain_failure (q : Params) (hv : LongTails.Setups.EndpointStochasticStationarity.spec.valid q)
    (A : Algorithm (Space q.d) (Space q.d) (Space q.d)) (N : ℕ)
    (hn : N ≤ lowerBudget (clean q)) : fails q A N := by
  obtain ⟨⟨hL,_,_,he⟩,hr,hd⟩ := hv
  have hv' : LongTails.Setups.HighDimensionalAbcNoiseNonconvex.spec.valid (clean q) := by
    refine ⟨hL,le_rfl,le_rfl,sq_nonneg _,he,hr,?_⟩
    simp only [clean, add_zero, zero_mul, zero_div]
    exact hd
  obtain ⟨π,hπ⟩ := LongTails.Proofs.AbcLowerBound.exists_failure (clean q) hv' A N hn
  exact ⟨_,_, Or.inl (chain_included q _ _ (hard_admissible (clean q) hv' π)), hπ⟩

lemma geometric_failure (q : Params) (hv : LongTails.Setups.EndpointStochasticStationarity.spec.valid q) (hd : 0 < q.d)
    (A : Algorithm (Space q.d) (Space q.d) (Space q.d)) (N : ℕ)
    (hn : 256 * (N : ℝ) ≤ q.k * Real.sqrt (q.L * q.Δ / q.ε ^ 2)) : fails q A N := by
  have hv' := hv.1
  obtain ⟨⟨hL,hΔ,_,he⟩,hr,_⟩ := hv
  let T := q.L * q.Δ / q.ε ^ 2
  have hT : 2 ^ 26 ≤ T := (le_div_iff₀ (by positivity : 0 < q.ε^2)).mpr hr
  have ht : 0 ≤ T := by linarith
  have hsq := Real.sq_sqrt ht
  let M := ⌊Real.sqrt T / 16⌋₊
  have hlo : Real.sqrt T / 16 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (M : ℝ) ≤ Real.sqrt T / 16 := Nat.floor_le (by positivity)
  have hm : 4 ≤ (M : ℝ) := by
    have h : 8192 ≤ Real.sqrt T := by nlinarith [Real.sqrt_nonneg T]
    linarith
  have hm' : 0 < (M : ℝ) := by linarith
  have hmax : (16 * (M : ℝ)) ^ 2 ≤ T :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 16 * (M : ℝ) ≤ Real.sqrt T) 2).trans_eq hsq
  have hsize := (le_div_iff₀ (by positivity : 0 < q.ε^2)).mp hmax
  have hΔ' : 0 < q.Δ := by nlinarith [sq_pos_of_pos he]
  let P := q.Δ / (16 * q.ε)
  let H := 8 * M * q.ε
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := by unfold H; positivity
  refine pulse_failure q hv' A N M hP hH (unitVector_norm q.d hd) hm ?_ ?_ ?_ ?_
  · unfold P H
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  · unfold P H
    exact le_of_eq (by field_simp; ring)
  · unfold H
    field_simp
    norm_num
  · change 256 * (N : ℝ) ≤ q.k * Real.sqrt T at hn
    have hmin : Real.sqrt T ≤ 32 * M := by linarith
    linarith [mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg q.k : (0:ℝ) ≤ _)]

lemma lower : NonConvergence LongTails.Setups.EndpointStochasticStationarity.spec (fun q _ =>
    let T := q.L * q.Δ / q.ε ^ 2
    let v := q.σ ^ 2 / q.ε ^ 2
    ⌊(T * (1 + v) + q.k * (Real.sqrt T + v)) / 2 ^ 56⌋₊ + 1) := by
  intro q hv A _ b hb
  let N := b 0
  have he := hv.1.2.2.2
  have hL := hv.1.1
  have hΔ := hv.1.2.1
  have hd : 0 < q.d := by
    have : (0:ℝ) < q.d := lt_of_lt_of_le (by positivity) hv.2.2
    exact_mod_cast this
  let T := q.L * q.Δ / q.ε ^ 2
  let v := q.σ ^ 2 / q.ε ^ 2
  have ht : 0 ≤ T := by unfold T; positivity
  have hv0 : 0 ≤ v := by unfold v; positivity
  have hn : (N : ℝ) ≤ (T * (1 + v) + q.k * (Real.sqrt T + v)) / 2 ^ 56 :=
    (Nat.floor_le (by positivity : 0 ≤ (T * (1 + v) + q.k * (Real.sqrt T + v)) /
      2 ^ 56)).trans' (by exact_mod_cast Nat.le_of_lt_succ (hb 0))
  rw [show b = fun _ => N from funext fun i => congrArg b (Subsingleton.elim i 0)]
  change fails q A N
  by_cases h : (N:ℝ) ≤ T * (1+v) / 2^53
  · apply chain_failure q hv A N
    apply Nat.le_floor
    refine h.trans_eq ?_
    unfold T v clean
    simp only [add_zero,zero_mul,zero_div]
    ring
  by_cases h1 : 256 * N ≤ (q.k : ℝ) * Real.sqrt T
  · exact geometric_failure q hv hd A N h1
  apply rare_failure q hv hd A N
  have h2 : 256 * N ≤ (q.k : ℝ) * v := by
    linarith [Nat.cast_nonneg N (α := ℝ)]
  unfold v at h2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h2
  exact h2

end

end LongTails.Proofs.CorruptionClippedSearch
