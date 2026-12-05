import LongTails.Proofs.SeparableLogisticFourthPulseFormula
import LongTails.Proofs.SeparableLogisticFourthBinomialFormula
import LongTails.Proofs.SeparableLogisticFourthPolynomialPair

namespace LongTails.Proofs.SeparableLogisticFourthWideRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFourthPulseRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (near : (p.R/p.γ)^2≤5) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=3+n^2/((n-3)^2-3)
    let q:=max p.ε (c-C)
    let L:=Real.log (2/p.ε)
    let K:=⌈2^19*(n+L+(L/Real.log (4/q))^2)⌉₊
    0<combined p ∧ ∀ (s : (gd p (combined p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (combined p)) (fun _=>K) s ξ)≤p.ε := by
  intro n c C q L K
  by_cases h : (p.R/p.γ)^2≤3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+1/(100*(p.n:ℝ))
  · rw [show combined p=LongTails.Algorithms.SeparableLogisticFourthPolynomialRate.rate p from ite_eq_left h]
    exact SeparableLogisticFourthPolynomialFormula.upper D hγ hε large h acc O hO
  by_cases small : (p.R/p.γ)^2≤4+1/256
  · rw [show combined p=rate p by unfold combined;dsimp only;rw [ite_eq_right h,ite_eq_left small]]
    exact SeparableLogisticFourthPulseFormula.upper D hγ hε large (le_of_not_ge h) small acc O hO
  rw [show combined p=LongTails.Algorithms.SeparableLogisticBinomialRate.rate p by
    unfold combined;dsimp only;rw [ite_eq_right h,ite_eq_right small]]
  exact SeparableLogisticFourthBinomialFormula.upper D hγ hε large (le_of_not_ge small) near acc O hO

lemma lower {p : Params} (I : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (base : 16/5≤(p.R/p.γ)^2)
    (near : (p.R/p.γ)^2≤5)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=3+n^2/((n-3)^2-3)
    let L:=Real.log (2/p.ε)
    let q:=max p.ε (c-C)
    let X:=L/Real.log (4/q)
    ∃ D : Instance p, ∀ j≤⌊(n+L+X^2)/2^40⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  apply SeparableLogisticFourthPolynomialPair.lower_of_gap I hγ hε he large base _ acc η hη
  let n:ℝ:=p.n
  change (10:ℝ)^6≤n at large
  have pos : 0<(n-3)^2-3 := by nlinarith only [large,sq_nonneg (n-4)]
  have h : 1≤n^2/((n-3)^2-3) := (le_div_iff₀ pos).mpr (by nlinarith only [large])
  change _≤3+n^2/((n-3)^2-3)+1
  linarith only [near,h]

end LongTails.Proofs.SeparableLogisticFourthWideRange
