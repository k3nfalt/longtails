import LongTails.Proofs.SeparableLogisticRelay.AdjustableAllSteps
import LongTails.Proofs.SeparableLogisticThermalAccuracy

namespace LongTails.Proofs.SeparableLogisticThreeSampleSeam

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma middle {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (hn:(p.n:ℕ)=3) {η:ℝ} (rate:0<η) (t:ℕ):
    let c:=(p.R/p.γ)^2;let H:=1/sqrt p.ε;let A:=min c H
    c*exp 100≤A^2 → 10^10*exp (2*10^31)≤log A → t≤⌊c*A/10^97⌋₊ →
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  intro c H A room deep price
  have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
  have hh:0<H:=one_div_pos.mpr (sqrt_pos.mpr ep)
  have ap:0<A:=lt_min cp hh
  let q:Params:={p with ε:=1/A^2}
  have eq:q.ε*A^2=1:=div_mul_cancel₀ _ (sq_pos_of_pos ap).ne'
  have cost:p.ε*H^2=1:=by dsimp only [H];rw [div_pow,one_pow,sq_sqrt ep.le];field_simp
  have weaker:p.ε≤q.ε:=by
    apply (le_div_iff₀ (sq_pos_of_pos ap)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le (min_le_right c H) 2) ep.le).trans_eq cost
  obtain ⟨D,fail⟩:=LogisticUniformCollision.Adjustable.all_steps (p:=q) hn rp gp (one_div_pos.mpr (sq_pos_of_pos ap))
    rate eq ap rfl deep (min_le_left c H) ((le_div_iff₀ (exp_pos _)).mpr room) t price
  exact SeparableLogisticThermalAccuracy.lower weaker t D fail

end LongTails.Proofs.SeparableLogisticThreeSampleSeam
