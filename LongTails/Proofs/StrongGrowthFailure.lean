import LongTails.Proofs.StrongGrowthSections
import LongTails.Setups.HighDimensionalStrongGrowthConfidence
import LongTails.Proofs.StrongGrowthSearch
import LongTails.Proofs.StrongGrowthPulse

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.StrongGrowthFailure

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open StrongGrowthGrid StrongGrowthMask StrongGrowthPulse StrongGrowthSearch
open StationarityPulse AbcHardOracle AbcLowerMeasure AbcHardExecution
open LongTails.Setups.StrongGrowthConfidence

variable {M K : ℕ}

open StrongGrowthSections

lemma integrated (hm : 176 ≤ M) (hk : 0 < K) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 352 * N * rate B ≤ M * L)
    (D : Fin (M * K) → Set (Streams × Streams)) (hmD : ∀ i, MeasurableSet (D i))
    (hc : ∀ u, 4 * δ * ((M : ℝ) * K - 44 * K -
      44 * K * rate (min B 1) * coinCount (gate B) u N / L) ≤
        ∑ i, stream.real (Prod.mk u ⁻¹' D i)) :
    2 * (((M * K : ℕ) : ℝ) * δ) ≤ ∑ i, (stream.prod stream).real (D i) := by
  have hint : Integrable (fun u => (coinCount (gate B) u N : ℝ)) stream := by
    apply (integrable_const (N : ℝ)).mono' (coinCount_measurable _ N).aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast coinCount_le (gate B) u N
  have hi := fun i => section_integral stream stream (hmD i)
  let C := 44 * K * rate (min B 1)
  let R : ℝ := (M : ℝ) * K - 44 * K
  have h := integral_mono
    (((integrable_const R).sub' ((hint.const_mul C).div_const L)).const_mul (4 * δ))
    (integrable_finsetSum Finset.univ fun i _ => (hi i).1) hc
  rw [integral_const_mul, integral_sub (integrable_const R) ((hint.const_mul C).div_const L),
    integral_const, probReal_univ, one_smul, integral_div, integral_const_mul,
    coinCount_integral _ (gate_bounds hB).1.le (gate_bounds hB).2, integral_finsetSum _
      (fun i _ => (hi i).1)] at h
  simp_rw [fun i => (hi i).2] at h
  refine le_trans ?_ h
  have h₁ : C * (N * gate B) / L ≤ M * (K : ℝ) / 4 := by
    rw [div_le_iff₀ hL]
    unfold C
    nlinarith only [mul_le_mul_of_nonneg_left (gate_rate hB)
      (show 0 ≤ (K : ℝ) * N by positivity), mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg K)]
  have h₂ : (176 : ℝ) ≤ M := by exact_mod_cast hm
  rw [Nat.cast_mul]
  unfold R
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (K : ℝ) * δ by positivity)]

lemma failure (q : Params) (hv : LongTails.Setups.HighDimensionalStrongGrowthConfidence.spec.valid q)
    (A : Algorithm (EuclideanSpace ℝ (Fin q.d)) (EuclideanSpace ℝ (Fin q.d))
      (EuclideanSpace ℝ (Fin q.d))) (N : ℕ)
    {P H : ℝ} (hP : 0 < P) (hH : 0 < H) (hB : 0 < q.B)
    {e : EuclideanSpace ℝ (Fin q.d)} (he : ‖e‖ = 1) (hm : 176 ≤ M) (hk : 0 < K)
    (hL : 2 * M * H ≤ q.L * P) (hε : q.ε < H * (1 / (4 * M)))
    (hK : Real.log (1 / (4 * q.δ)) ≤ K)
    (hN : 352 * N * rate q.B ≤ M * Real.log (1 / (4 * q.δ))) :
    ∃ i : Fin (M * K), ¬ spec.successful q (shiftedLoss P H e i)
      (fun w : A.Seed × (ℕ → ℝ × ℝ) => execute (instrument (oracleValue P H q.B e i)) A
        (fun _ => N) w.1 w.2)
      ⟨(A.law : Measure _).prod (Measure.infinitePi fun _ : ℕ => unif.prod unif),
        inferInstance⟩ := by
  by_contra! hs
  let out (i : Fin (M * K)) (w : A.Seed × (ℕ → ℝ × ℝ)) :=
    execute (instrument (oracleValue P H q.B e i)) A (fun _ => N) w.1 w.2
  let D (i : Fin (M * K)) := {w | ‖gradient (shiftedLoss P H e i) (out i w)‖ ≤ q.ε}
  let μ := (A.law : Measure A.Seed)
  let ν := Measure.infinitePi fun _ : ℕ => unif.prod unif
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hd (i) : MeasurableSet (D i) := by
    have h : LipschitzWith ⟨q.L, hv.1.le⟩ (gradient (shiftedLoss P H e i)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, loss_eq hP H e hm', loss_eq hP H e hm']
      exact field_lip hP hH he hm' hL i x y
    exact measurableSet_le (h.continuous.measurable.comp (show Measurable (out i) from
      (hs i).1)).norm measurable_const
  have hδ := hv.2.2.2.1
  have hℓ : 0 < Real.log (1 / (4 * q.δ)) :=
    Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith [hv.2.2.2.2.1]))
  have hsum (s : A.Seed) :
      2 * (((M * K : ℕ) : ℝ) * q.δ) ≤ ∑ i, ν.real (Prod.mk s ⁻¹' (D i)ᶜ) := by
    let F := fun i => pair ⁻¹' (Prod.mk s ⁻¹' (D i)ᶜ)
    have hf (i) : MeasurableSet (F i) :=
      pair_preserving.measurable (measurable_prodMk_left (hd i).compl)
    have hp (i) : ν.real (Prod.mk s ⁻¹' (D i)ᶜ) = (stream.prod stream).real (F i) := by
      unfold ν F Measure.real
      rw [← pair_preserving.map_eq, Measure.map_apply pair_preserving.measurable
        (measurable_prodMk_left (hd i).compl)]
    simp_rw [hp]
    apply integrated hm hk hB hδ hℓ N hN F hf
    intro u
    apply conditional (by omega) hk hB hδ hK hℓ A s P H e u N
    intro i v h
    change ¬ ‖gradient (shiftedLoss P H e i) (out i (s, pair (u, v)))‖ ≤ q.ε
    unfold out
    rw [loss_eq hP H e hm', vector, gap, h, sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact not_le.mpr ((hε.trans_le (mul_le_mul_of_nonneg_left (mass_lower hm') hH.le)).trans_le
      (le_abs_self _))
  have hi := fun i => section_integral μ ν (hd i).compl
  have ha := integral_mono (integrable_const _) (integrable_finsetSum Finset.univ
    fun i _ => (hi i).1) hsum
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => (hi i).1)] at ha
  simp_rw [fun i => (hi i).2] at ha
  have hb (i) : (μ.prod ν).real (D i)ᶜ ≤ q.δ := by
    rw [measureReal_compl (hd i), probReal_univ]
    linarith [show 1 - q.δ ≤ (μ.prod ν).real (D i) from (hs i).2]
  have hc := ha.trans (Finset.sum_le_sum (fun i _ => hb i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have hm0 : 0 < M := by omega
  linarith [show 0 < ((M * K : ℕ) : ℝ) * q.δ by positivity]

end LongTails.Proofs.StrongGrowthFailure
