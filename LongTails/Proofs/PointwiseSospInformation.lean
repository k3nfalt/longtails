import LongTails.Proofs.PointwiseSospSimulation
import LongTails.Proofs.FiniteSumNondualLowerBound

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LongTails.Proofs.PointwiseSospInformation

open PointwiseSospSimulation FiniteSumNondualLowerAveraging FiniteSumNondualLowerHiding
open SmoothConvexFiniteHiding FiniteSumNondualLowerBound Classical MeasureTheory OracleTemplate

variable {d m : ℕ} {a β R : ℝ}

lemma bad_fraction (hr : 0 < R) (A : Policy d) (seed : A.Seed)
    (T : ℕ) (hT : T < m) (D : ℝ) (hD : 0 < D) (hd : D + (m + 1 : ℕ) ≤ d)
    (hsize : 4 * (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * R) ^ 2 / (1 / 20) ^ 2) ≤ D) :
    4 * (∑ w : CoordinateWords d m,
      if bad a β R A seed T (coordinateEmbedding w) then (1 : ℝ) else 0) ≤
      Fintype.card (CoordinateWords d m) := by
  have h := bounded_prefix_bad_count (2 * R) (1 / 20) D (by positivity) (by norm_num) hD.le hd
    (fun j : Fin (T + 1) => j.val + 1) (fun j => by omega) (observe a β R A seed T)
    (fun j π ρ hπ => by
      unfold observe
      rw [sim_prefix a β R A seed π ρ j.val hπ])
  have he : ((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).filter
      (fun w => ∃ j : Fin (T + 1), ∃ π : Fin (m + 1) ↪ Fin d, List.ofFn π = w ∧
        0 < hits (largeSet (2 * R) (1 / 20) (observe a β R A seed T j π)) (w.drop (j.val + 1)))) =
      ((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).filter
        (fun w => ∃ π : Fin (m + 1) ↪ Fin d, List.ofFn π = w ∧ bad a β R A seed T π)) := by
    apply Finset.filter_congr
    intro w _
    constructor
    · rintro ⟨j, π, hπ, hj⟩
      exact ⟨π, hπ, j, by simpa only [hπ] using hj⟩
    · rintro ⟨π, hπ, j, hj⟩
      exact ⟨j, π, hπ, by simpa only [hπ] using hj⟩
  have h' : D * (((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).filter
      (fun w => ∃ j : Fin (T + 1), ∃ π : Fin (m + 1) ↪ Fin d, List.ofFn π = w ∧
        0 < hits (largeSet (2 * R) (1 / 20) (observe a β R A seed T j π)) (w.drop (j.val + 1)))).card : ℝ) ≤
      (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * R) ^ 2 / (1 / 20) ^ 2) *
        (distinctWords (m + 1) (Finset.univ : Finset (Fin d))).card := by simpa using h
  rw [he, ← RelativeHessianAveraging.embedding_indicator_sum (bad a β R A seed T)] at h'
  have ht : 0 ≤ ((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).card : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hsize ht
  simp only [CoordinateWords, Fintype.card_coe]
  apply (mul_le_mul_iff_left₀ hD).mp
  linarith only [h', hm]

lemma average {a β : ℝ} (hr : 0 < R) (A : Policy d) (seed : A.Seed)
    (T : ℕ) (hT : T < m) (D : ℝ) (hD : 0 < D) (hd : D + (m + 1 : ℕ) ≤ d)
    (hsize : 4 * (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * R) ^ 2 / (1 / 20) ^ 2) ≤ D)
    (err : CoordinateWords d m → ℝ)
    (hpos : ∀ w, 0 ≤ err w)
    (hgood : ∀ w, ¬bad a β R A seed T (coordinateEmbedding w) → 4 ≤ err w) :
    3 * (Fintype.card (CoordinateWords d m) : ℝ) ≤ ∑ w, err w := by
  have hb := bad_fraction (a := a) (β := β) hr A seed T hT D hD hd hsize
  have hp (w : CoordinateWords d m) : (4 : ℝ) - 4 *
      (if bad a β R A seed T (coordinateEmbedding w) then (1 : ℝ) else 0) ≤ err w := by
    split_ifs with h
    · simpa using hpos w
    · simpa using hgood w h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

lemma some_failure {Ω : Type} [MeasurableSpace Ω] {W : Type} [Fintype W]
    (P : ProbabilityMeasure Ω) (err : Ω → W → ℝ) (hc : 0 < Fintype.card W)
    (hpoint : ∀ ω, 3 * (Fintype.card W : ℝ) ≤ ∑ w, err ω w)
    (hi : ∀ w, Integrable (fun ω => err ω w) (P : Measure _))
    (hu : ∀ w, (∫ ω, err ω w ∂(P : Measure _)) ≤ 2) : False := by
  let : IsProbabilityMeasure (P : Measure Ω) := P.prop
  have hs := integral_mono (integrable_const _) (integrable_finsetSum Finset.univ
    (fun w _ => hi w)) hpoint
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ
    (fun w _ => hi w)] at hs
  have hub := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hu w)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hub
  have hcr : (0 : ℝ) < Fintype.card W := by exact_mod_cast hc
  linarith

end LongTails.Proofs.PointwiseSospInformation
