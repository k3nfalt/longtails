import LongTails.Proofs.SeparableLogisticFifthInnerFormula
import LongTails.Proofs.SeparableLogisticFifthPulseFormula
import LongTails.Proofs.SeparableLogisticFifthBinomialFormula
import LongTails.Proofs.SeparableLogisticFifthPolynomialPair

namespace LongTails.Proofs.SeparableLogisticFifthWideRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFifthPulseRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (near : (p.R/p.γ)^2≤6) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=4+n^2/((n-4)^2-4)
    let q:=max p.ε (c-C)
    let L:=Real.log (2/p.ε)
    let K:=⌈2^38*(n+L^2+(L/Real.log (4/q))^3)⌉₊
    0<combined p ∧ ∀ (s : (gd p (combined p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (combined p)) (fun _=>K) s ξ)≤p.ε := by
  intro n c C q L K
  by_cases close : c≤C+1/(100*n)
  · rw [show combined p=LongTails.Algorithms.SeparableLogisticFifthInnerRate.rate p from ite_eq_left close]
    exact SeparableLogisticFifthInnerFormula.upper D hγ hε large close acc O hO
  by_cases small : c≤5+1/256
  · rw [show combined p=rate p from (ite_eq_right close).trans (ite_eq_left small)]
    exact SeparableLogisticFifthPulseFormula.upper D hγ hε large (le_of_not_ge close) small acc O hO
  rw [show combined p=LongTails.Algorithms.SeparableLogisticBinomialRate.rate p from (ite_eq_right close).trans (ite_eq_right small)]
  exact SeparableLogisticFifthBinomialFormula.upper D hγ hε large (le_of_not_ge small) near acc O hO

end LongTails.Proofs.SeparableLogisticFifthWideRange
