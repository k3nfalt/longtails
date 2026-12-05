import LongTails.Algorithms.SeparableLogisticFourContactChoice
import LongTails.Proofs.SeparableLogisticFourContactExecution
import LongTails.Proofs.SeparableLogisticFourContactOuter
import LongTails.Proofs.SeparableLogisticSingleHelperExecution
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticFourContactChoice

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFourContactChoice

lemma success {p:Params} (D:Instance p) (hγ:0<p.γ) (hε:0<p.ε) (he:p.ε<Real.log 2)
    (hn:(p.n:ℕ)=4) (cu:(p.R/p.γ)^2≤10) (O:Oracle (Point p) (Point p × Bool)) (hO:spec.admissible p D O) :
    let η:=rate p
    0<η ∧ ∀ (s:(gd p η).Seed) (ξ:(j:ℕ) → O.Seed j),
      loss D.val (execute O (gd p η) (fun _=>limit p) s ξ)≤p.ε := by
  intro η
  by_cases old : (p.R/p.γ)^2<9 ∧ below p≤transition p
  · have eq : η=LongTails.Algorithms.SeparableLogisticSingleHelperRate.rate p := by unfold η rate;rw [ite_eq_left old]
    rw [eq,limit,ite_eq_left old.1,min_eq_left old.2]
    exact SeparableLogisticSingleHelperExecution.success D hγ hε he hn old.1 O hO
  have cap : limit p=transition p := by
    unfold limit;split
    next low=>exact min_eq_right (le_of_not_ge (fun h=>old ⟨low,h⟩))
    next _=>rfl
  by_cases near:(p.R/p.γ)^2≤9+1/2^32
  · have eq : η=LongTails.Algorithms.SeparableLogisticFourContactRate.rate p := by unfold η rate;rw [ite_eq_right old,ite_eq_left near]
    rw [eq,cap];exact SeparableLogisticFourContactExecution.success D hγ hε he hn near O hO
  have eq : η=LongTails.Algorithms.SeparableLogisticUniformRates.finiteRate p := by unfold η rate;rw [ite_eq_right old,ite_eq_right near]
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled D hγ
  obtain ⟨pos,hit⟩:=SeparableLogisticUniformExecution.finite_stopped D hR hγ hε (by omega)
  have cost:=SeparableLogisticFourContactOuter.count hn hε (by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]) (le_of_not_ge near) cu
  rw [eq,cap];refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D _ O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ cost hit

end LongTails.Proofs.SeparableLogisticFourContactChoice
