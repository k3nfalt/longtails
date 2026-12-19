import LongTails.Proofs.SaddleSimulation
import LongTails.Proofs.FiniteSumNondualLowerBound

namespace LongTails.Proofs.SaddleAveraging

open LongTails.Setups.EnvelopeSaddle SaddleSimulation SaddleScaling RelativeHessianSimulation
open FiniteSumNondualLowerExposure FiniteSumNondualLowerHiding FiniteSumNondualLowerAveraging
open SmoothConvexFiniteHiding OracleTemplate MeasureTheory Classical

noncomputable section

def miss (p : Bounds) (ad : (Point p.toPublic → ℝ) → Prop) (A : Alg p) (T : ℕ) : Prop :=
  ∃ f : Point p.toPublic → ℝ, ad f ∧
    ¬ success p.toProfile f (fun ω : A.Seed × (ℕ → Unit) =>
        execute (exactOracle p f) A (fun _ => T) ω.1 ω.2)
      ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩

def failure (p : Bounds) := miss p (fun f => legal p f (exactOracle p f))

variable {p : Bounds}

lemma average_for (ad : (Point p.toPublic → ℝ) → Prop) {ι : Type} [Fintype ι] (hc : 0 < Fintype.card ι)
    (hp : Regular p) (A : Alg p) (T : ℕ) (f : ι → Point p.toPublic → ℝ)
    (had : ∀ i, ad (f i))
    (havg : ∀ (seed : A.Seed) (ξ : ℕ → Unit),
      3 * (∑ i, if stationary p.toPublic (f i)
        (execute (exactOracle p (f i)) A (fun _ => T) seed ξ) then (1 : ℝ) else 0) ≤
        Fintype.card ι) : miss p ad A T := by
  by_contra hn
  let Ω := A.Seed × (ℕ → Unit)
  let P : ProbabilityMeasure Ω :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  let S (i : ι) : Set Ω := {ω | stationary p.toPublic (f i)
    (execute (exactOracle p (f i)) A (fun _ => T) ω.1 ω.2)}
  have h (i : ι) : MeasurableSet (S i) ∧ 1 - p.η ≤ (P : Measure Ω).real (S i) := by
    by_contra hi
    exact hn ⟨f i, had i, hi⟩
  let I (i : ι) := (S i).indicator (fun _ => (1 : ℝ))
  have hi (i) : Integrable (I i) (P : Measure Ω) := (integrable_const _).indicator (h i).1
  have hl (i) : 1 / 2 ≤ ∫ ω, I i ω ∂(P : Measure Ω) := by
    unfold I
    rw [integral_indicator_const _ (h i).1, smul_eq_mul, mul_one]
    linarith [(h i).2, hp.half]
  have hu (ω : Ω) : 3 * ∑ i, I i ω ≤ Fintype.card ι := by
    simpa only [I, S, Set.indicator, Set.mem_ofPred_eq] using havg ω.1 ω.2
  have hs : Integrable (fun ω => ∑ i, I i ω) (P : Measure Ω) :=
    integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hh := integral_mono (hs.const_mul 3) (integrable_const _) hu
  have he := integral_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => hi i)
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, he] at hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [show (0 : ℝ) < Fintype.card ι by exact_mod_cast hc]

lemma average_steps (ad : (Point p.toPublic → ℝ) → Prop) {ι : Type} [Fintype ι] (hc : 0 < Fintype.card ι)
    (hp : Regular p) (A : Alg p) (T : ℕ) (f : ι → Point p.toPublic → ℝ)
    (had : ∀ i, ad (f i))
    (havg : ∀ (seed : A.Seed),
      3 * (∑ i, if stationary p.toPublic (f i)
        (A.output ((step p A (f i))^[T] (A.initial seed))) then (1 : ℝ) else 0) ≤
        Fintype.card ι) : miss p ad A T := by
  refine average_for ad hc hp A T f had ?_
  intro seed ξ
  simp only [output_eq]
  exact havg seed

lemma average {ι : Type} [Fintype ι] (hc : 0 < Fintype.card ι)
    (hp : Regular p) (A : Alg p) (T : ℕ) (f : ι → Point p.toPublic → ℝ)
    (had : ∀ i, legal p (f i) (exactOracle p (f i)))
    (havg : ∀ (seed : A.Seed) (ξ : ℕ → Unit),
      3 * (∑ i, if stationary p.toPublic (f i)
        (execute (exactOracle p (f i)) A (fun _ => T) seed ξ) then (1 : ℝ) else 0) ≤
        Fintype.card ι) : failure p A T :=
  average_for _ hc hp A T f had havg

private lemma filtered {α : Type} {P : α → Prop} {d : DecidablePred P} {S : Finset α} {w : α}
    (hw : w ∈ S) (h : P w) : w ∈ @Finset.filter α P d S :=
  (@Finset.mem_filter α P d S w).mpr ⟨hw, h⟩

lemma bad_fraction {m : ℕ} (hp : Regular p) (A : Alg p) (seed : A.Seed)
    (T : ℕ) (hT : T < m) (D : ℝ) (hD : 0 < D) (hd : D + (m + 1 : ℕ) ≤ p.d)
    (hsize : 3 * (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * radius p m) ^ 2 / (1 / 2 ^ 85) ^ 2) ≤ D) :
    3 * (∑ w : CoordinateWords p.d m,
      if bad p A seed T (coordinateEmbedding w) then (1 : ℝ) else 0) ≤
      Fintype.card (CoordinateWords p.d m) := by
  have h := bounded_prefix_bad_count (2 * radius p m) (1 / 2 ^ 85) D
    (mul_nonneg (by norm_num) (radius_pos hp m).le) (by norm_num) hD.le hd
    (fun j : Fin (T + 1) => j.val + 1) (fun j => by omega)
    (observed p A seed T)
    (fun j π ρ hπ => by
      unfold observed
      rw [prefix_eq p A seed π ρ j.val hπ])
  rw [Fintype.card_fin] at h
  have h' : D * (∑ w : CoordinateWords p.d m,
      if bad p A seed T (coordinateEmbedding w) then (1 : ℝ) else 0) ≤
      (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * radius p m) ^ 2 / (1 / 2 ^ 85) ^ 2) *
        (distinctWords (m + 1) (Finset.univ : Finset (Fin p.d))).card := by
    rw [RelativeHessianAveraging.embedding_indicator_sum (bad p A seed T)]
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw, π, hπ, j, hj⟩ := Finset.mem_filter.mp hw
    refine filtered hw ?_
    exact ⟨j, π, hπ, by simpa only [hπ] using hj⟩
  have ht : 0 ≤ ((distinctWords (m + 1) (Finset.univ : Finset (Fin p.d))).card : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hsize ht
  simp only [CoordinateWords, Fintype.card_coe]
  apply (mul_le_mul_iff_left₀ hD).mp
  linarith

lemma hidden_failure {m : ℕ} (hp : Regular p) (A : Alg p)
    (T : ℕ) (hT : T < m) (D : ℝ) (hD : 0 < D) (hd : D + (m + 1 : ℕ) ≤ p.d)
    (hsize : 3 * (T + 1 : ℕ) * (m + 1 : ℕ) * ((2 * radius p m) ^ 2 / (1 / 2 ^ 85) ^ 2) ≤ D)
    (hgap : 10 * (m + 1 : ℕ) * 2 ^ 320 ≤ p.Δ * EnvelopeScale.rate p) :
    failure p A T := by
  have hmd : m + 1 ≤ p.d := by
    have hh : ((m + 1 : ℕ) : ℝ) ≤ p.d := by linarith
    exact_mod_cast hh
  refine average (FiniteSumNondualLowerBound.coordinateWords_card_pos p.d m hmd) hp A T
    (fun w => objective p (axes (coordinateEmbedding w))) ?_ ?_
  · intro w
    exact ⟨regularity _ _, growth hp (axes_orthonormal _), gap_bound hp hgap _, fun _ _ _ => rfl⟩
  intro seed ξ
  apply le_trans _ (bad_fraction hp A seed T hT D hD hd hsize)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro w _
  split_ifs with hs hb hb
  · exact le_rfl
  · exact (hb (event_bad hp A seed ξ T hT _ hs)).elim
  · exact zero_le_one
  · exact le_rfl

end

end LongTails.Proofs.SaddleAveraging
