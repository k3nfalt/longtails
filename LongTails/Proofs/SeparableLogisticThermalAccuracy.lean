import LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticThermalAccuracy

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma lower {p:Params} {e η:ℝ} (weaker:p.ε≤e) (t:ℕ) (D:Instance {p with ε:=e})
    (fail:e<loss D.val ((stoppedStep D.val η)^[t] 0)):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let d:Data p:=⟨D.val.x,D.val.positive⟩
  have all (j:ℕ) (le:j≤t):e<loss D.val ((step D.val η)^[j] 0):=by
    exact lt_of_not_ge (fun hit=>fail.not_ge (stopped_reaches D.val η le hit))
  have match' (j:ℕ):loss d ((step d η)^[j] 0)=loss D.val ((step D.val η)^[j] 0):=rfl
  have strict (j:ℕ) (le:j≤t):p.ε<loss d ((step d η)^[j] 0):=by rw [match'];exact weaker.trans_lt (all j le)
  refine ⟨⟨d,D.property.1,D.property.2⟩,?_⟩
  rw [stopped_of_miss d η t (fun j lt=> strict j lt.le)]
  exact strict t le_rfl

end LongTails.Proofs.SeparableLogisticThermalAccuracy
