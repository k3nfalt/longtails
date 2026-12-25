import LongTails.Proofs.LogisticWordVisitRate

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.LogisticTargetLoss

namespace LongTails.Proofs.LogisticTargetMisses

noncomputable def chooseRate (d e : ℕ) (a b : ℝ) := if d ≤ e then a else b

lemma choose_hit {p : Params} (I : Instance p) {d e : ℕ} {a b : ℝ}
    (ha : 0 < a ∧ loss I.val ((stoppedStep I.val a)^[d] 0) ≤ p.ε)
    (hb : 0 < b ∧ loss I.val ((stoppedStep I.val b)^[e] 0) ≤ p.ε) :
    let η := chooseRate d e a b
    0 < η ∧ loss I.val ((stoppedStep I.val η)^[min d e] 0) ≤ p.ε := by
  by_cases h : d ≤ e
  · simpa only [chooseRate,ite_eq_left h,min_eq_left h] using ha
  · simpa only [chooseRate,ite_eq_right h,min_eq_right (le_of_not_ge h)] using hb

noncomputable def bestStep (p : Params) : ℝ :=
  let H := 1/Real.sqrt p.ε
  let b := ⌈2144*(p.R/p.γ)^2*H⌉₊
  chooseRate (sampleCount p) (min (visitCount p) b) (sampleRate p)
    (chooseRate (visitCount p) b (visitRate p) (H/p.R^2))

lemma best_hit {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/Real.sqrt p.ε)
    (I : Instance p) {b : ℕ} (sc : sampleCount p ≤ b) :
    0 < bestStep p ∧ loss I.val ((stoppedStep I.val (bestStep p))^[
      min b (min (visitCount p) ⌈2144*(p.R/p.γ)^2*(1/Real.sqrt p.ε)⌉₊)] 0) ≤ p.ε := by
  have ⟨n5, hc, ep, eu, gp, _⟩ := hp
  have e1 := eu.trans (by linarith only [Real.log_two_lt_d9] : Real.log 2 < 1)
  obtain ⟨v,j,hj,good⟩ := visit_hit I (by omega) gp ep e1 (few_rows ep e1 fine)
    (by linarith only [hc])
  obtain ⟨scalar,_,samples⟩ := fine_hits hp fine I
  have visits := choose_hit I ⟨v,stopped_reaches _ _ hj good⟩ scalar
  have all := choose_hit I samples visits
  exact ⟨all.1,later I.val _ (min_le_min sc le_rfl) all.2⟩

end LongTails.Proofs.LogisticTargetMisses
