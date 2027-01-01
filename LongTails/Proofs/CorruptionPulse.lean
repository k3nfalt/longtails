import LongTails.Proofs.CorruptionAdaptation
import LongTails.Proofs.StationarityPulseOracle

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.StationaritySearch

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Proofs.StationarityPulse LongTails.Proofs.StationarityPulseOracle
open scoped RealInnerProductSpace

lemma pulse_failure (q : Params) (hv : spec.valid q)
    (A : Algorithm (Space q.d) (Space q.d) (Space q.d)) (N M : ℕ)
    {P H : ℝ} (hP : 0 < P) (hH : 0 < H) {e : Space q.d} (he : ‖e‖ = 1)
    (hm : 4 ≤ (M : ℝ)) (hL : 2 * M * H ≤ q.L * P)
    (hΔ : 2 * (P * H * (1 / M)) ≤ q.Δ) (hε : 2*q.ε ≤ H * (1 / (4*M)))
    (hN : 8 * (N : ℝ) ≤ M * (q.k + 1 : ℝ)) : fails q A N := by
  classical
  have hpos := hv.2.2.2
  have hm' : 1 ≤ (M : ℝ) := by linarith
  let f := fun i : Fin M => loss P H e i
  let v := (H * mass M) • e
  let b := fun (_ : Space q.d) (_ : ℝ) => v
  let O := fun i => forge (gradient (f i)) b q.k
  let U := fun (i : Fin M) (z : A.Seed × (ℕ → ℝ)) => execute (O i) A (fun _ => N) z.1 z.2
  let G := fun i z => ‖gradient (f i) (U i z)‖
  let Q := (A.law : Measure A.Seed).prod stream
  have had (i : Fin M) : spec.admissible {q with σ := 0} (f i) (O i) := by
    apply forged_admissible q (f i) b _ _ (-(P * H * (1/M))) _ _ measurable_const
    · intro x
      unfold f
      rw [loss_eq hP H e hm']
      exact loss_grad hP H e hm' i x
    · intro x y
      unfold f
      rw [loss_eq hP H e hm', loss_eq hP H e hm']
      exact field_lip hP hH he hm' hL i x y
    · exact fun x => (abs_le.mp (loss_bound hP hH e hm' i x)).1
    · unfold f
      linarith [(abs_le.mp (loss_bound hP hH e hm' i q.x0)).2]
  by_contra hfail
  unfold fails at hfail
  push Not at hfail
  have hi (i : Fin M) : Integrable (G i) Q ∧ (∫ z, G i z ∂Q) ≤ q.ε :=
    (hfail (f i) (O i) (Or.inr (had i))).2
  let hit := fun (i : Fin M) (x : Space q.d) => signal i (⟪e,x⟫ / P) ≠ 0
  have huniq : ∀ i j x, hit i x → hit j x → i = j := fun i j x => signal_unique i j _
  have hpt (z : A.Seed × (ℕ → ℝ)) :
      5 / 4 * M * q.ε ≤ ∑ i, G i z := by
    let X := path A z.1 v
    let V := fun i => (visits A z.1 v (hit i) N).card
    let y := A.output (X N)
    let E := fun i => if hit i y then (1:ℝ) else 0
    have hsim (i : Fin M) (hk : V i ≤ q.k) : U i z = y := by
      apply forged_execution (gradient (f i)) b q.k A z.1 z.2 N X rfl
        (fun n => Function.iterate_succ_apply' (fun s => A.update s v) n (A.initial z.1))
      apply le_trans _ hk
      unfold changes V visits
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : hit i (A.query (X j)).2
      · rw [ite_eq_left h]
        split <;> decide
      have hz : signal i (⟪e,(A.query (X j)).2⟫ / P) = 0 := not_ne_iff.mp h
      have hsame : v = gradient (f i) (A.query (X j)).2 := by
        unfold f
        rw [loss_eq hP H e hm', field, hz, sub_zero]
      rw [ite_eq_left hsame]
      exact Nat.zero_le _
    have hp (i : Fin M) : 2*q.ε * (q.k+1 : ℝ) ≤ (q.k+1 : ℝ) * G i z +
        2*q.ε * V i + (2*q.ε * (q.k+1 : ℝ)) * E i := by
      have hg : 0 ≤ G i z := norm_nonneg _
      have hE : 0 ≤ E i := by unfold E; split <;> norm_num
      by_cases hk : V i ≤ q.k
      · by_cases hh : hit i y
        · unfold E
          rw [ite_eq_left hh, mul_one]
          exact le_add_of_nonneg_left (by positivity)
        have gg : 2*q.ε ≤ G i z := by
          unfold G
          rw [hsim i hk]
          unfold f
          rw [loss_eq hP H e hm', field, show signal i (⟪e,y⟫ / P) = 0 from not_ne_iff.mp hh,
            sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs]
          exact (hε.trans (mul_le_mul_of_nonneg_left (mass_lower hm') hH.le)).trans (le_abs_self _)
        linarith [mul_le_mul_of_nonneg_left gg (by positivity : (0:ℝ) ≤ q.k + 1),
          show 0 ≤ 2*q.ε * V i by positivity,
          show 0 ≤ (2*q.ε * (q.k+1 : ℝ)) * E i by positivity]
      have hh : (q.k:ℝ) + 1 ≤ V i := by exact_mod_cast Nat.lt_of_not_ge hk
      exact le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hs
    have hv' : (∑ i, (V i : ℝ)) ≤ N := total_visits A z.1 v hit huniq N
    have he' : ∑ i, E i ≤ 1 := exclusive hit huniq y
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < q.k + 1)
    linarith [mul_le_mul_of_nonneg_left hv' hpos.le,
      mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*q.ε * (q.k+1 : ℝ)),
      mul_le_mul_of_nonneg_right hN hpos.le,
      mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ q.ε * (q.k+1 : ℝ))]
  have h := integral_mono (integrable_const _) (integrable_finsetSum Finset.univ
    (fun i _ => (hi i).1)) hpt
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => (hi i).1)] at h
  have h' := h.trans (Finset.sum_le_sum fun i _ => (hi i).2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  nlinarith

end

end LongTails.Proofs.CorruptionClippedSearch
