import LongTails.Proofs.RelativeRootOracle
import LongTails.Proofs.SmoothConvexFiniteHiding
import LongTails.Proofs.FiniteSumNondualLowerBound

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Classical MeasureTheory
open scoped BigOperators

namespace LongTails.Proofs.RelativeRootHiding

open MintyChainGeometry (ball ball_norm_le ball_of_le)
open SmoothConvexFiniteHiding RelativeRootEmbedding RelativeRootField RelativeRootOracle
open FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure FiniteSumNondualLowerAveraging

variable {d k : ℕ} {S : Type*}

noncomputable def simulatedState (δ : ℝ) (π : Fin (k + 2) ↪ Fin d)
    (query : S → EuclideanSpace ℝ (Fin d)) (update : S → EuclideanSpace ℝ (Fin d) → S)
    (initial : S) : ℕ → S
  | 0 => initial
  | t + 1 =>
    let s := simulatedState δ π query update initial t
    update s (simulate δ π t (query s))

lemma simulatedState_prefix (δ : ℝ) (π ρ : Fin (k + 2) ↪ Fin d)
    (query : S → EuclideanSpace ℝ (Fin d)) (update : S → EuclideanSpace ℝ (Fin d) → S)
    (initial : S) (t : ℕ) (h : ∀ j : Fin (k + 2), j.val < t → π j = ρ j) :
    simulatedState δ π query update initial t =
      simulatedState δ ρ query update initial t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (fun j hj => h j (by omega))
    simp only [simulatedState, he]
    rw [simulate_prefix δ π ρ t _ (fun j hj => h j (by omega))]

lemma simulatedState_coupling (M δ : ℝ) (hm : 4096 ≤ M) (hd : 0 < δ) (hu : δ ≤ 1/M)
    (hs : (k+1 : ℝ) * δ^2 ≤ 1/64) (π : Fin (k + 2) ↪ Fin d)
    (query : S → EuclideanSpace ℝ (Fin d)) (update : S → EuclideanSpace ℝ (Fin d) → S)
    (initial : S) (T : ℕ) (hT : T ≤ k)
    (hgood : ∀ t < T, ∀ j : Fin (k + 2), t ≤ j.val →
      |ball 32 (query (simulatedState δ π query update initial t)) (π j)| ≤ δ) :
    simulatedState δ π query update initial T =
      (fun s => update s (reply M δ π (query s)))^[T] initial := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have he := ih (by omega) (fun t ht => hgood t (by omega))
    rw [simulatedState, ← reply_simulate hm hd.le hu hs π T (by omega) _ (hgood T (by omega)), he,
      Function.iterate_succ_apply']

noncomputable def observation (δ : ℝ) (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : S)
    (t : Fin (k + 2)) (π : Fin (k + 2) ↪ Fin d) : EuclideanSpace ℝ (Fin d) :=
  let s := simulatedState δ π query update initial t.val
  ball 32 (if t.val < k then query s else output s)

lemma observation_prefix (δ : ℝ) (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : S)
    (t : Fin (k + 2)) (π ρ : Fin (k + 2) ↪ Fin d)
    (h : ∀ j : Fin (k + 2), j.val < t.val → π j = ρ j) :
    observation δ query output update initial t π =
      observation δ query output update initial t ρ := by
  unfold observation
  rw [simulatedState_prefix δ π ρ query update initial t.val h]

def coordinateBad (δ : ℝ) (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : S)
    (π : Fin (k + 2) ↪ Fin d) : Prop :=
  ∃ t : Fin (k + 2), 0 < hits
    (largeSet 32 δ (observation δ query output update initial t π))
    ((List.ofFn π).drop t.val)

lemma good_observation_small (δ : ℝ)
    (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : S)
    (π : Fin (k + 2) ↪ Fin d)
    (hgood : ¬ coordinateBad δ query output update initial π)
    (t j : Fin (k + 2)) (hj : t.val ≤ j.val) :
    |observation δ query output update initial t π (π j)| ≤ δ := by
  apply not_largeSet_small _ _ _ (ball_norm_le 32 (by norm_num) _)
  intro h
  exact hgood ⟨t, hits_drop_positive π t.val _ j hj h⟩

noncomputable def lossAt (M : ℝ) (π : Fin (k+2) ↪ Fin d) (x : E d) := x - M • axis π

lemma good_execution_lower (M δ : ℝ) (hm : 4096 ≤ M) (hd : 0 < δ) (hu : δ ≤ 1/M)
    (hs : (k+1 : ℝ) * δ^2 ≤ 1/64)
    (query output : S → E d) (update : S → E d → S) (initial : S)
    (π : Fin (k+2) ↪ Fin d) (hgood : ¬ coordinateBad δ query output update initial π) :
    M / 2 ≤ ‖lossAt M π (output ((fun s => update s (reply M δ π (query s)))^[k] initial))‖ := by
  have hp : 0 < M := by linarith
  have he := simulatedState_coupling M δ hm hd hu hs π query update initial k le_rfl
    (fun t ht j hj => by
      have h := good_observation_small δ query output update initial π hgood
        ⟨t, by omega⟩ j hj
      simpa only [observation, ht, ↓reduceIte] using h)
  rw [← he]
  let x := output (simulatedState δ π query update initial k)
  have h := good_observation_small δ query output update initial π hgood
    ⟨k, by omega⟩ (Fin.last (k+1)) (by simp)
  simp only [observation, lt_self_iff_false, ↓reduceIte] at h
  change |ball 32 x (π (Fin.last (k+1)))| ≤ δ at h
  change M / 2 ≤ ‖x - M • axis π‖
  have hn := norm_sub_norm_le x (M • axis π)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, axis_norm, mul_one] at hn
  have hb := height_lip π x (M • axis π)
  have hr : height π (M • axis π) = M := by simp [height, real_inner_smul_right, axis_norm]
  rw [hr, abs_le] at hb
  by_cases hx : ‖x‖ ≤ 32
  · rw [ball_of_le 32 x hx, ← axis_inner] at h
    change |height π x| ≤ δ at h
    linarith [(abs_le.mp h).2, (div_le_one hp).mpr (show 1 ≤ M by linarith)]
  · have hf := far_height hm hu π x hx h
    have hu' : ‖x‖ / M ≤ ‖x‖ / 4 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
    linarith [(abs_le.mp hf).2]

lemma bad_sum_bound (δ D : ℝ) (hr : 0 < δ) (hD : 0 ≤ D)
    (hDs : D + (k + 2 : ℕ) ≤ d)
    (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : S) :
    D * (∑ w : CoordinateWords d (k+1), if coordinateBad δ query output update initial
      (coordinateEmbedding w) then (1 : ℝ) else 0) ≤
      (k + 2 : ℕ) ^ 2 * (32 ^ 2 / δ ^ 2) * Fintype.card (CoordinateWords d (k+1)) := by
  let bad := fun π : Fin (k + 2) ↪ Fin d => coordinateBad δ query output update initial π
  have he (w : CoordinateWords d (k+1)) : bad (coordinateEmbedding w) ↔
      ∃ t : Fin (k + 2), ∃ π : Fin (k + 2) ↪ Fin d, List.ofFn π = w.val ∧
        0 < hits (largeSet 32 δ
          (observation δ query output update initial t π)) (w.val.drop t.val) := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, coordinateEmbedding w, coordinateEmbedding_labels w,
        by simpa only [coordinateEmbedding_labels] using ht⟩
    · rintro ⟨t, π, hπ, ht⟩
      have hp : π = coordinateEmbedding w := by
        apply Function.Embedding.ext
        intro j
        exact congrFun (List.ofFn_injective (hπ.trans (coordinateEmbedding_labels w).symm)) j
      exact ⟨t, by simpa only [hp, ← coordinateEmbedding_labels w] using ht⟩
  let P := fun w : List (Fin d) => ∃ t : Fin (k + 2), ∃ π : Fin (k + 2) ↪ Fin d,
    List.ofFn π = w ∧ 0 < hits (largeSet 32 δ
      (observation δ query output update initial t π)) (w.drop t.val)
  have hs : (∑ w : CoordinateWords d (k+1), if bad (coordinateEmbedding w) then (1 : ℝ) else 0) =
      (((distinctWords (k + 2) (Finset.univ : Finset (Fin d))).filter P).card : ℝ) := by
    simp_rw [he]
    exact subtype_indicator_sum _ P
  change D * (∑ w : CoordinateWords d (k+1), if bad (coordinateEmbedding w) then (1 : ℝ) else 0) ≤ _
  rw [hs]
  have h := bounded_prefix_bad_count (d := d) (K := k + 2) 32 δ D
    (by norm_num) (by positivity) hD hDs (fun t : Fin (k + 2) => t.val)
    (fun t => t.isLt.le) (observation δ query output update initial)
    (observation_prefix δ query output update initial)
  simp only [Fintype.card_fin, CoordinateWords, Fintype.card_coe, pow_two, mul_assoc] at h ⊢
  convert h using 1
  apply congrArg (fun s : Finset (List (Fin d)) => D * (s.card : ℝ))
  ext w
  simp only [Finset.mem_filter, P]

lemma execution_average (M δ D ε : ℝ) (hm : 4096 ≤ M) (hr : 0 < δ) (hu : δ ≤ 1/M)
    (hsig : (k+1 : ℝ) * δ^2 ≤ 1/64) (hD : 0 < D) (hDs : D + (k + 2 : ℕ) ≤ d)
    (hsize : 4 * ((k + 2 : ℕ) ^ 2 * (32 ^ 2 / δ ^ 2)) ≤ D)
    (hε : 0 ≤ ε) (hgap : 4 * ε ≤ M)
    (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : S) :
    3 * ε * Fintype.card (CoordinateWords d (k+1)) ≤
      2 * ∑ w : CoordinateWords d (k+1), ‖lossAt M (coordinateEmbedding w)
        (output ((fun s => update s (reply M δ (coordinateEmbedding w) (query s)))^[k]
          initial))‖ := by
  let bad := fun w : CoordinateWords d (k+1) =>
    coordinateBad δ query output update initial (coordinateEmbedding w)
  let nb : ℝ := ∑ w, if bad w then (1 : ℝ) else 0
  have hb := bad_sum_bound δ D hr hD.le hDs query output update initial
  have hcard : (0 : ℝ) ≤ Fintype.card (CoordinateWords d (k+1)) := Nat.cast_nonneg _
  have hnb : 4 * nb ≤ Fintype.card (CoordinateWords d (k+1)) := by
    have h1 : D * (4 * nb) ≤ D * Fintype.card (CoordinateWords d (k+1)) := by
      have h2 := mul_le_mul_of_nonneg_right hsize hcard
      change D * nb ≤ _ at hb
      nlinarith
    exact le_of_mul_le_mul_left h1 hD
  have hloss (w : CoordinateWords d (k+1)) : 2 * ε * (1 - if bad w then (1 : ℝ) else 0) ≤
      ‖lossAt M (coordinateEmbedding w)
        (output ((fun s => update s (reply M δ (coordinateEmbedding w) (query s)))^[k]
          initial))‖ := by
    by_cases hw : bad w
    · simp only [hw, ↓reduceIte, sub_self, mul_zero]
      exact norm_nonneg _
    · simp only [hw, ↓reduceIte, sub_zero, mul_one]
      have h := good_execution_lower M δ hm hr hu hsig query output update initial
        (coordinateEmbedding w) hw
      linarith
  have hs := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (CoordinateWords d (k+1)))) =>
    hloss w)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  change 2 * ε * (Fintype.card (CoordinateWords d (k+1)) - nb) ≤ _ at hs
  nlinarith [mul_le_mul_of_nonneg_left hnb hε]

lemma exists_failure {Ω : Type*} [MeasurableSpace Ω] (M δ D ε : ℝ)
    (hm : 4096 ≤ M) (hr : 0 < δ) (hu : δ ≤ 1/M)
    (hsig : (k+1 : ℝ) * δ^2 ≤ 1/64) (hD : 0 < D) (hDs : D + (k + 2 : ℕ) ≤ d)
    (hsize : 4 * ((k + 2 : ℕ) ^ 2 * (32 ^ 2 / δ ^ 2)) ≤ D)
    (hε : 0 < ε) (hgap : 4 * ε ≤ M)
    (query output : S → EuclideanSpace ℝ (Fin d))
    (update : S → EuclideanSpace ℝ (Fin d) → S) (initial : Ω → S) (P : ProbabilityMeasure Ω) :
    ∃ π : Fin (k + 2) ↪ Fin d,
      let loss := fun ω => ‖lossAt M π
        (output ((fun s => update s (reply M δ π (query s)))^[k] (initial ω)))‖
      ¬ (Integrable loss (P : Measure Ω) ∧ (∫ ω, loss ω ∂(P : Measure Ω)) ≤ ε) := by
  by_contra h
  push Not at h
  let loss := fun (w : CoordinateWords d (k+1)) (ω : Ω) =>
    ‖lossAt M (coordinateEmbedding w)
      (output ((fun s => update s (reply M δ (coordinateEmbedding w) (query s)))^[k]
        (initial ω)))‖
  have hi (w : CoordinateWords d (k+1)) : Integrable (loss w) (P : Measure Ω) :=
    (h (coordinateEmbedding w)).1
  have upper (w : CoordinateWords d (k+1)) : (∫ ω, loss w ω ∂(P : Measure Ω)) ≤ ε :=
    (h (coordinateEmbedding w)).2
  have hs : Integrable (fun ω => ∑ w, loss w ω) (P : Measure Ω) :=
    integrable_finsetSum Finset.univ (fun w _ => hi w)
  have hp := integral_mono (integrable_const
    (3 * ε * Fintype.card (CoordinateWords d (k+1))))
    (hs.const_mul 2) (fun ω => execution_average M δ D ε hm hr hu hsig hD hDs hsize
      hε.le hgap query output update (initial ω))
  have he := integral_finsetSum Finset.univ (fun w (_ : w ∈ Finset.univ) => hi w)
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, he] at hp
  have hb : (∑ w : CoordinateWords d (k+1), ∫ ω, loss w ω ∂(P : Measure Ω)) ≤
      Fintype.card (CoordinateWords d (k+1)) * ε := by
    calc
      _ ≤ ∑ _ : CoordinateWords d (k+1), ε := Finset.sum_le_sum (fun w _ => upper w)
      _ = _ := by simp
  have hd : k + 2 ≤ d := by
    have hh : ((k + 2 : ℕ) : ℝ) ≤ d := by linarith
    exact_mod_cast hh
  have hc : (0 : ℝ) < Fintype.card (CoordinateWords d (k+1)) := by
    exact_mod_cast FiniteSumNondualLowerBound.coordinateWords_card_pos d (k+1) hd
  change _ ≤ 2 * ∑ w : CoordinateWords d (k+1), ∫ ω, loss w ω ∂(P : Measure Ω) at hp
  nlinarith [mul_pos hε hc]

end LongTails.Proofs.RelativeRootHiding
