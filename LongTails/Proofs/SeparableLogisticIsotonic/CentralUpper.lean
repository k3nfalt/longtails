import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper

open LongTails.Algorithms.SeparableLogisticContactStep LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticAccuracyRange

lemma choose_old {r:Prop} [Decidable r] {v old new:ℕ} (backup:r→v≤new) (known:v≤old) :
    v≤(if r then min old new else old) := by
  split
  · exact le_min known (backup ‹r›)
  · exact known

lemma planned {p:Params} (D:Instance p) (yp:0<p.γ) (ep:0<p.ε) (cp:1≤(p.R/p.γ)^2)
    (O:Oracle (Point p) (Point p × Bool)) (law:spec.admissible p D O) :
    let C:=(p.R/p.γ)^2
    let _h:=scale p.n C p.ε
    let η:=choice p.n C p.ε/p.R^2
    0<η ∧ ∀(s:(gd p η).Seed) (ξ:(k:ℕ)→O.Seed k),
      loss D.val (OracleTemplate.execute O (gd p η) (fun _=>count p) s ξ)≤p.ε := by
  intro C h η
  have nn:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have rp:0<p.R:=(SeparableLogisticNormalization.rows_scaled D yp).1
  exact ⟨div_pos (nn.trans_le (le_max_left ..)) (sq_pos_of_pos rp),Balance.accurate D yp ep cp O law⟩

end LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper
