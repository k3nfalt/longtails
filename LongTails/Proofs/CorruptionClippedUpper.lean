import LongTails.Proofs.CorruptionClippedPath
import LongTails.Proofs.CorruptionClippedMoments
import LongTails.Proofs.CorruptionClippedTuning
import LongTails.Proofs.MixedNoiseSelectors

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Algorithms.CorruptionClippedSearch
open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open OracleTemplate.MixedNoise

lemma gradient_growth {G : E → E} {L η : ℝ} (hl : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hL : 0 < L) (hη : 0 < η) (x : E) (R : ℝ) (m : ℕ) (y : ℕ → E) (t : ℕ) :
    ‖G (point x η R m y t)‖ ≤ ‖G x‖ + t * (L*η) := by
  induction t with
  | zero => simp [point]
  | succ t ih =>
    let X := point x η R m y
    have h : ‖X (t+1) - X t‖ ≤ η := by
      let v := batch R (fun i : Fin m => y (t*m+i.val))
      change ‖X t - η • direction v - X t‖ ≤ η
      rw [show X t - η • direction v - X t = -(η • direction v) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (direction_le v)
    have hh := (norm_sub_norm_le (G (X (t+1))) (G (X t))).trans
      ((hl _ _).trans (mul_le_mul_of_nonneg_left h hL.le))
    push_cast
    unfold X at hh
    linarith

lemma uniform_output {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (N : ℕ) (G : ℕ → W → ℝ) (hm : ∀ t, Measurable (G t)) (hi : ∀ t, Integrable (G t) P)
    (ε : ℝ) (hs : ∑ t ∈ Finset.range (N+1), (∫ w, G t w ∂P) ≤ (N+1 : ℕ) * ε) :
    let Q := (PMF.uniformOfFintype (Fin (N+1))).toMeasure.prod P
    let F := fun z : Fin (N+1) × W => G z.1.val z.2
    Integrable F Q ∧ ∫ z, F z ∂Q ≤ ε := by
  let F := fun z : Fin (N+1) × W => G z.1.val z.2
  let U := (PMF.uniformOfFintype (Fin (N+1))).toMeasure
  have hf : Measurable F := measurable_from_prod_countable_right fun j => hm j.val
  have hfi : Integrable F (U.prod P) := by
    exact (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun j => hi j.val), Integrable.of_finite⟩
  refine ⟨hfi, ?_⟩
  change ∫ z, F z ∂U.prod P ≤ ε
  rw [integral_prod F hfi, integral_uniform_finite, Fintype.card_fin,
    inv_mul_le_iff₀ (by positivity)]
  rw [← Fin.sum_univ_eq_sum_range] at hs
  exact hs

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector
  LongTails.Setups.AdaptiveHeavyTailSimplex.instBorelSpaceVector in
lemma upper : Convergence spec (fun q _ => calls q) := by
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  intro q hv f O ho
  obtain ⟨g,p,ξ,a,s,hg,hl,ha,hΔ,hm,hi,hu,hv',hs⟩ := ho
  obtain ⟨hm0,he,hsize,hb,hinit,hscale,hprice,hbudget⟩ := tuning q hv
  obtain ⟨hL,_,_,hε⟩ := hv
  let η := q.ε / (8 * q.L)
  let R := radius q
  let m := width q
  let N := rounds q
  let P := (O.law : Measure (Tape O))
  let Y := answers q.x0 η R m O
  let X := fun t w => point q.x0 η R m (Y w) t
  let G := fun t w => ‖gradient f (X t w)‖
  let Z := fun t w (i : Fin m) => g (X t w) (ξ (t*m+i.val) w)
  let D := fun t w => debt q.ε R (gradient f (X t w)) (Z t w)
  have hη : 0 < η := by unfold η; positivity
  have hstep : q.L * η = q.ε / 8 := by unfold η; field_simp
  have hR : 0 < R := hε.trans_le he
  have hX (t : ℕ) : Measurable (X t) :=
    (point_meas q.x0 η R m t).comp (answers_meas q.x0 η R m O s)
  have hgr := (LongTails.Proofs.AbcSgdRate.gradient_continuous hl).measurable
  have hG (t : ℕ) : Measurable (G t) := (hgr.comp (hX t)).norm
  have hI (t : ℕ) : Integrable (G t) P := by
    apply Integrable.of_bound (hG t).aestronglyMeasurable (‖gradient f q.x0‖ + t * (q.L*η))
    apply Filter.Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G t w from norm_nonneg _)]
    exact gradient_growth hl hL hη q.x0 R m (Y w) t
  have hD (t : ℕ) : Integrable (D t) P ∧
      (∫ w, D t w ∂P) ≤ ∫ w, (q.ε + G t w) / 16 ∂P :=
    adaptive_debt s hε hR hm0 hsize hb he (gradient f) hgr hm hi hu hv' hs q.x0 η t (hI t)
  let I := Finset.range (N+1)
  have hpath : ∀ᵐ w ∂P, 3 / 4 * (∑ t ∈ I, G t w) ≤
      (N+1 : ℕ) * q.ε / 4 + ∑ t ∈ I, D t w := by
    filter_upwards [s.cap] with w hw
    have hk := hw (sites q.x0 η R m (Y w)) (Y w) ((N+1)*m)
      (fun i _ => answers_reply q.x0 η R m O w i)
    rw [← faults_sum _ _ _ _ hm0] at hk
    exact path_cost hg hl ha q.x0 hΔ hL hε hη hstep hR hm0 (N+1) q.k hinit hscale hprice
      (Y w) (fun t => Z t w) hk
  have hj := integral_mono_ae ((integrable_finsetSum I (fun t _ => hI t)).const_mul _)
    ((integrable_const _).add (integrable_finsetSum I (fun t _ => (hD t).1))) hpath
  simp only [Pi.add_apply] at hj
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hI t),
    integral_add (integrable_const _) (integrable_finsetSum I (fun t _ => (hD t).1)),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun t _ => (hD t).1)] at hj
  have hd (t : ℕ) : (∫ w, D t w ∂P) ≤ (q.ε + ∫ w, G t w ∂P) / 16 := by
    have h := (hD t).2
    rwa [integral_div, integral_add (integrable_const _) (hI t), integral_const,
      probReal_univ, one_smul] at h
  have hsum := Finset.sum_le_sum (s := I) (fun t _ => hd t)
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    show I.card = N+1 from Finset.card_range _, nsmul_eq_mul] at hsum
  have htotal : ∑ t ∈ I, (∫ w, G t w ∂P) ≤ (N+1 : ℕ) * q.ε := by
    linarith [show 0 ≤ ((N+1 : ℕ) : ℝ) * q.ε by positivity]
  have hout (j : Fin (N+1)) (w : Tape O) :
      execute O (algorithm q) (fun _ => calls q) j w = X j.val w :=
    execute_method q.x0 η R m O w N (calls q) j
      ((Nat.mul_le_mul_right _ (Nat.le_succ N)).trans hbudget)
  change spec.successful q f (fun z : Fin (N+1) × Tape O =>
    execute O (algorithm q) (fun _ => calls q) z.1 z.2) _
  simp only [hout]
  exact ⟨measurable_from_prod_countable_right fun j => hX j.val,
    uniform_output P N G hG hI q.ε htotal⟩

end

end LongTails.Proofs.CorruptionClippedSearch
