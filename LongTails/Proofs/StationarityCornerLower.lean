import LongTails.Proofs.HighProbabilityLowerAssembly
import LongTails.Proofs.StationarityPulseOracle

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.StationarityCornerLower

open LongTails.Proofs.StationarityPulse LongTails.Proofs.StationaritySearch
open LongTails.Proofs.StationarityPulseOracle
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.HighProbabilityTwoPointFailure
open LongTails.Setups.HighDimensionalHighProbabilityStationarity

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

lemma failure (q : Params) (hv : spec.valid q)
    (A : Algorithm (EuclideanSpace ℝ (Fin q.d)) (EuclideanSpace ℝ (Fin q.d))
      (EuclideanSpace ℝ (Fin q.d))) (N : ℕ) {M : ℕ}
    {P H p : ℝ} (hP : 0 < P) (hH : 0 < H) (hp : 0 < p) (hp' : p < 1)
    {e : EuclideanSpace ℝ (Fin q.d)} (he : ‖e‖ = 1) (hm : 4 ≤ M)
    (hL : 2 * M * H ≤ q.L * P)
    (hε : q.ε < H * (1 / (4 * M)))
    (hδ : q.δ < 1 / 4)
    (hN : 4 * N * Real.log (1 / (1 - p)) ≤ M * Real.log (1 / (4 * q.δ))) :
    ∃ i : Fin M, ¬ spec.successful q (loss P H e i)
      (fun w : A.Seed × (ℕ → ℝ) => execute (masked (sample P H p e i)) A (fun _ => N) w.1 w.2)
      ⟨(A.law : Measure _).prod stream, inferInstance⟩ := by
  classical
  by_contra! hs
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  let out (i : Fin M) (w : A.Seed × (ℕ → ℝ)) :=
    execute (masked (sample P H p e i)) A (fun _ => N) w.1 w.2
  let D (i : Fin M) := {w | ‖gradient (loss P H e i) (out i w)‖ ≤ q.ε}
  have hmeas (i) : MeasurableSet (D i) := by
    have hK : LipschitzWith ⟨q.L, hv.1.le⟩ (gradient (loss P H e i)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, loss_eq hP H e hm', loss_eq hP H e hm']
      exact field_lip hP hH he hm' hL i x y
    have h : Measurable (out i) := (hs i).1
    exact measurableSet_le (hK.continuous.measurable.comp h).norm measurable_const
  apply search_bound A N ((H * mass M) • e)
    (fun i x => signal i (⟪e, x⟫ / P) ≠ 0) (fun i j x => signal_unique i j _)
    (sample P H p e) hp.le hp' hv.2.2.2.1 hδ _ hm hN (fun i => (D i)ᶜ)
    (fun i => (hmeas i).compl)
  · intro i
    rw [measureReal_compl (hmeas i), probReal_univ]
    have h : 1 - q.δ ≤ ((A.law : Measure _).prod stream).real (D i) := (hs i).2
    linarith
  · intro i s ξ h
    have hz : signal i (⟪e, out i (s, ξ)⟫ / P) = 0 := not_ne_iff.mp h
    change ¬ ‖gradient (loss P H e i) (out i (s, ξ))‖ ≤ q.ε
    rw [loss_eq hP H e hm', field, hz, sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact not_le.mpr ((hε.trans_le (mul_le_mul_of_nonneg_left (mass_lower hm') hH.le)).trans_le
      (le_abs_self _))
  · intro i x ω hx
    rcases hx with hx|hx
    · simp [sample, not_ne_iff.mp hx]
    · simp [sample, reveal, not_le.mpr hx]

lemma lower :
    NonConvergence spec (fun q _ =>
      let V := q.L * q.Δ
      let ℓ := Real.log (1 / (4 * q.δ))
      ⌊max ((V * (1 + q.σ ^ 2 / q.ε ^ 2) + q.σ ^ 2 * ℓ) / (2 ^ 54 * q.ε ^ 2))
        (Real.sqrt V * ℓ / (128 * q.ε * Real.log (1 + V / q.σ ^ 2)))⌋₊ + 1) := by
  intro q hv A hA b hb
  let V := q.L * q.Δ
  let ℓ := Real.log (1 / (4 * q.δ))
  let a := Real.log (1 + V / q.σ ^ 2)
  let C := (V * (1 + q.σ ^ 2 / q.ε ^ 2) + q.σ ^ 2 * ℓ) / (2 ^ 54 * q.ε ^ 2)
  by_cases hc : b 0 ≤ ⌊C⌋₊
  · apply HighProbabilityLowerAssembly.nonConvergence q hv A hA b
    intro i
    rw [Subsingleton.elim i 0]
    exact Nat.lt_succ_of_le hc
  have hn := Nat.le_of_lt_succ (hb 0)
  change b 0 ≤ ⌊max C (Real.sqrt V * ℓ / (128 * q.ε * a))⌋₊ at hn
  rw [max_eq_right (show C ≤ Real.sqrt V * ℓ / (128 * q.ε * a) by
    by_contra! h; rw [max_eq_left h.le] at hn; exact hc hn)] at hn
  have hn0 : 0 < b 0 := lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hc)
  have hr := (Nat.le_floor_iff' hn0.ne').mp hn
  have hb0 : (0 : ℝ) < b 0 := by exact_mod_cast hn0
  obtain ⟨hL, hσ, hε, hδ, hδ1, hreg, hd⟩ := hv
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hreg
  have hΔ : 0 < q.Δ := pos_of_mul_pos_right hV hL.le
  have hs : 0 < q.σ := by
    by_contra! h
    have hz := le_antisymm h hσ
    simp [a, hz] at hr
    linarith
  have ha : 0 < a := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hd' : q.δ < 1 / 4 := by
    by_contra! h
    have hz := le_antisymm hδ1 h
    norm_num [ℓ, hz] at hr
    linarith
  have hl : 0 < ℓ := Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  let M := ⌊Real.sqrt V / (16 * q.ε)⌋₊
  have hsq := Real.sq_sqrt hV.le
  have hbig : 8 ≤ Real.sqrt V / (16 * q.ε) := by
    rw [le_div_iff₀ (by positivity)]
    change 2 ^ 54 * q.ε ^ 2 ≤ V at hreg
    nlinarith [Real.sqrt_nonneg V, sq_pos_of_pos hε]
  have hfloor : (M : ℝ) ≤ Real.sqrt V / (16 * q.ε) := Nat.floor_le (by positivity)
  have hfl : Real.sqrt V / (16 * q.ε) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 4 ≤ M := by exact_mod_cast (show (4 : ℝ) ≤ M by linarith)
  have hm' : 0 < (M : ℝ) := by linarith
  have hmax := (le_div_iff₀ (by positivity)).mp hfloor
  have hmin : Real.sqrt V ≤ 32 * M * q.ε := by
    have := (div_lt_iff₀ (by positivity)).mp hfl
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M by linarith) hε.le]
  have hsize : (16 * M * q.ε) ^ 2 ≤ V := by
    rw [← hsq]
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  let P := q.Δ / (16 * q.ε)
  let H := 8 * M * q.ε
  let p := V / (V + q.σ ^ 2)
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := by unfold H; positivity
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := by unfold p; rw [div_lt_one (by positivity)]; nlinarith
  have hsm : 2 * M * H ≤ q.L * P := by
    unfold P H
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    unfold V at hsize
    nlinarith
  have hgap : 2 * (P * H * (1 / M)) ≤ q.Δ := by
    unfold P H
    exact le_of_eq (by field_simp; ring)
  have hvar : H ^ 2 * (1 / p - 1) ≤ q.σ ^ 2 := by
    rw [show 1 / p - 1 = q.σ ^ 2 / V by unfold p; field_simp; ring]
    rw [← mul_div_assoc, div_le_iff₀ hV]
    have hh : H ^ 2 ≤ V := by unfold H; nlinarith [sq_nonneg ((M : ℝ) * q.ε)]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg q.σ)]
  have hacc : q.ε < H * (1 / (4 * M)) := by unfold H; field_simp; linarith
  have hN : 4 * b 0 * Real.log (1 / (1 - p)) ≤ M * ℓ := by
    rw [show 1 / (1 - p) = 1 + V / q.σ ^ 2 by
      rw [show 1 - p = q.σ ^ 2 / (V + q.σ ^ 2) by unfold p; field_simp; ring]
      field_simp
      ring]
    change 4 * b 0 * a ≤ M * ℓ
    rw [le_div_iff₀ (by positivity)] at hr
    apply le_of_mul_le_mul_right _ hε
    nlinarith [mul_le_mul_of_nonneg_right hmin hl.le]
  have hd0 : 0 < q.d := by
    have : (0 : ℝ) < q.d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast this
  have he := unitVector_norm q.d hd0
  obtain ⟨i, hi⟩ := failure q ⟨hL, hσ, hε, hδ, hδ1, hreg, hd⟩ A (b 0) hP hH hp hp' he hm hsm
    hacc hd' hN
  rw [show b = fun _ => b 0 from funext fun i => congrArg b (Subsingleton.elim i 0)]
  exact ⟨_, _, admissible q hP hH hp hp'.le he (by linarith) i hsm hgap hvar, hi⟩

end LongTails.Proofs.StationarityCornerLower
