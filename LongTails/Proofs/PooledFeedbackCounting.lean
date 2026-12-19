import LongTails.Proofs.PooledFeedbackTiming
import LongTails.Proofs.SmoothConvexFiniteExpectation

open MeasureTheory
open LongTails.Setups.PooledErrorFeedback

namespace LongTails.Proofs.PooledFeedback.Shape

open SmoothConvexFiniteHiding SmoothConvexFiniteAveraging
open FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure
open FiniteSumNondualLowerAveraging FiniteSumNondualLowerBound

variable {k d b m : ℕ} {S : Type} (p : Shape k) (D : ℝ)
    (Q : S → Vec d) (U : S → Vec d → S) (s : S) (out : S → Vec d)

noncomputable def loss (b : ℕ) (w : CoordinateWords d k) : ℝ :=
  let π := coordinateEmbedding w
  let z := play D (p.field π (k+1)) Q U s b
  p.obj π (out z.state) + p.c * p.a

lemma average (hb : b < (k+1)*m)
    (hd : ((m : ℝ)-1) * (4*p.c) ≤ D)
    (hsize : 2 * (((k+1)*(b+1) : ℕ) : ℝ) * (k+1 : ℕ) *
        ((3*p.R)^2 / p.δ^2) + (k+1 : ℕ) ≤ d) :
    p.c * p.a / 2 * Fintype.card (CoordinateWords d k) ≤
      2 * ∑ w, p.loss D Q U s out b w := by
  classical
  let J := Fin (k+1) × Fin (b+1)
  let r := fun i : J => i.1.val
  let X := fun (i : J) (π : Labels d k) => p.view π D Q U s out b i
  let bad (w : List (Fin d)) := ∃ i : J, ∃ π : Labels d k, List.ofFn π = w ∧
    0 < hits (largeSet (3*p.R) p.δ (X i π)) (w.drop (r i))
  let B := (Fintype.card J : ℝ) * (k+1 : ℕ) * ((3*p.R)^2 / p.δ^2)
  have hR := p.hR
  have hδ := p.hδ
  have hB : 0 < B := by
    simp only [B, J, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hds : 2*B + (k+1 : ℕ) ≤ (d : ℝ) := by
    unfold B J
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith only [hsize]
  have hp (i : J) (π ρ : Labels d k)
      (h : ∀ j : Fin (k+1), j.val < r i → π j = ρ j) : X i π = X i ρ := by
    unfold X view
    rw [p.sim_prefix π D Q U s ρ _ _ h]
  have h := bounded_prefix_bad_count (3*p.R) p.δ (2*B) (by positivity) hδ (by positivity)
    hds r (fun i => i.1.isLt.le) X hp
  have hbad : 2 * (∑ w : CoordinateWords d k, if bad w.val then (1 : ℝ) else 0) ≤
      Fintype.card (CoordinateWords d k) := by
    rw [subtype_indicator_sum, Fintype.card_coe]
    apply le_of_mul_le_mul_left _ hB
    rw [← mul_assoc, mul_comm B 2]
    exact h
  apply finite_good_average (fun w : CoordinateWords d k => bad w.val) _ _ (by
    have := p.ha
    have := p.hc
    positivity) _ _ hbad
  · intro w
    unfold loss
    exact neg_le_iff_add_nonneg.mp (p.obj_ge _ _)
  · intro w hw
    apply p.safe_loss _ D Q U s out hb hd
    intro i hi j hj
    apply not_largeSet_small _ _ _ hi
    intro ht
    apply hw
    refine ⟨i, coordinateEmbedding w, coordinateEmbedding_labels w, ?_⟩
    have hh := hits_drop_positive (coordinateEmbedding w) (r i)
      (largeSet (3*p.R) p.δ (X i (coordinateEmbedding w))) j hj ht
    rw [coordinateEmbedding_labels] at hh
    exact hh

lemma obstruction {Ω : Type} [MeasurableSpace Ω]
    (init : Ω → S) (P : ProbabilityMeasure Ω) (ε : ℝ) (he : 4*ε < p.c * p.a)
    (hb : b < (k+1)*m) (hd : ((m : ℝ)-1) * (4*p.c) ≤ D)
    (hkd : k+1 ≤ d)
    (hsize : 2 * (((k+1)*(b+1) : ℕ) : ℝ) * (k+1 : ℕ) *
        ((3*p.R)^2 / p.δ^2) + (k+1 : ℕ) ≤ d) :
    ∃ w : CoordinateWords d k,
      let F := fun ω => p.loss D Q U (init ω) out b w
      ¬ (Integrable F (P : Measure Ω) ∧ (∫ ω, F ω ∂(P : Measure Ω)) ≤ ε) := by
  classical
  by_contra hn
  push Not at hn
  let F := fun (w : CoordinateWords d k) (ω : Ω) => p.loss D Q U (init ω) out b w
  have hi (w) : Integrable (F w) (P : Measure Ω) := (hn w).1
  have hu (w) : (∫ ω, F w ω ∂(P : Measure Ω)) ≤ ε := (hn w).2
  have hs := integrable_finsetSum Finset.univ (fun w _ => hi w)
  have hp := integral_mono (integrable_const
    (p.c * p.a / 2 * Fintype.card (CoordinateWords d k))) (hs.const_mul 2)
      (fun ω => p.average D Q U (init ω) out hb hd hsize)
  have ht := integral_finsetSum Finset.univ (fun w _ => hi w)
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, ht] at hp
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hu w)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hc : (0 : ℝ) < Fintype.card (CoordinateWords d k) := by
    exact_mod_cast coordinateWords_card_pos d k hkd
  linarith only [mul_lt_mul_of_pos_right he hc, hp, hh]

end LongTails.Proofs.PooledFeedback.Shape
