import LongTails.Proofs.PowerMarginPanelMark
import LongTails.Proofs.PowerMarginPanelFuture

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open DuelingBinaryTesting

variable (D : Decoder k d) (L δ r : ℝ) (xs : List (Point d))
  (P : Memory k d) (x : Point d) (p : Grid k d × Grid k d)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma fork_le (U : Finset (Fin k)) :
    penalty L U * fork D L δ r xs x (store P x U) p ≤ tally D L δ r (x::xs) P p := by
  rw [tally]
  exact single_le_sum (f:=fun J => penalty L J * fork D L δ r xs x (store P x J) p)
    (fun J _ => mul_nonneg (by unfold penalty; positivity) ((fork_light _).pos p))
    (mem_univ U)

@[simp] lemma store_nil : store P x ∅ = P := by ext; simp [store]

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma marked_le {J : Finset (Fin k)} (h : p ∈ permit D P x J r) :
    mix (mark δ J.card) (exp J.card * tally D L δ r xs (store P x J) p)
      (tally D L δ r xs P p) ≤ fork D L δ r xs x P p := by
  let t (I : Finset (Fin k)) := weight δ I * (permit D P x I r).indicator
    (tally D L δ r xs (store P x I)) p
  have ht (I) : 0 ≤ t I := mul_nonneg (weight_nn _ _)
    (Set.indicator_nonneg (fun q _ => (tally_light _ _ _ _ _ _).pos q) _)
  have he : t ∅ = tally D L δ r xs P p := by
    unfold t
    rw [Set.indicator_of_mem (by simp [permit,pool,cluster]),weight,ite_eq_left rfl,one_mul,store_nil]
  by_cases hj : J = ∅
  · refine le_trans ?_ (show t ∅ ≤ ∑ I, t I from single_le_sum (fun i _ => ht i) (mem_univ _))
    simp [hj,mix,mark,he]
  refine le_trans ?_ (show ∑ I ∈ ({J,∅} : Finset (Finset (Fin k))), t I ≤ ∑ I, t I from
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ht i))
  rw [sum_pair hj,he,mix,←mul_assoc]
  apply add_le_add
  · unfold t
    rw [Set.indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right (mark_paid _ _) ((tally_light _ _ _ _ _ _).pos p)
  exact mul_le_of_le_one_left ((tally_light _ _ _ _ _ _).pos p)
    (sub_le_self _ (mark_mem _ _).1)

lemma debit (U : Finset (Fin k)) {J : Finset (Fin k)}
    (h : p ∈ permit D (store P x U) x J r) :
    mix (mark δ J.card)
      (J.card + log (tally D L δ r xs (store (store P x U) x J) p))
      (log (tally D L δ r xs (store P x U) p)) ≤
      log (tally D L δ r (x::xs) P p) + 10*L*U.card := by
  let q := mark δ J.card
  let a := tally D L δ r xs (store (store P x U) x J) p
  let b := tally D L δ r xs (store P x U) p
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (tally_one _ _ _ _ _ _ _)
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (tally_one _ _ _ _ _ _ _)
  have hh := mark_mem δ J.card
  have hc : exp (mix q (J.card + log a) (log b)) ≤
      mix q (exp (J.card + log a)) (exp (log b)) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hh.1 (sub_nonneg.mpr hh.2)
      (by ring : q+(1-q)=1)
  rw [exp_add,exp_log ha,exp_log hb] at hc
  have hm := mul_le_mul_of_nonneg_left (hc.trans (marked_le D L δ r xs _ x p h))
    (by unfold penalty; positivity : 0 ≤ penalty L U)
  have he := hm.trans (fork_le D L δ r xs P x p U)
  rw [penalty,←exp_nat_mul,←exp_add,←le_log_iff_exp_le
    (lt_of_lt_of_le zero_lt_one (tally_one _ _ _ _ _ _ _))] at he
  change mix q (J.card + log a) (log b) ≤ _
  linarith only [he]

end LongTails.Proofs.PowerMarginPanel
