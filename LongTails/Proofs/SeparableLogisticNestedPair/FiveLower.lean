import LongTails.Proofs.SeparableLogisticNestedPair.VariableHorizon
import LongTails.Proofs.SeparableLogisticNestedPair.ModerateSteps

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
open SeparableLogisticThreeSampleTime (epochs pairs)
open ExpandedClock (horizon)
noncomputable section

lemma fiveLower {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    (ep:0<p.ε) (small:p.ε<Real.log 2) (large:(10:ℝ)^100≤(p.R/p.γ)^2)
    (acc:p.ε*((p.R/p.γ)^2)^20≤1) (η:ℝ) (rate:0<η) (T:ℕ)
    (cap:T≤⌊((p.R/p.γ)^2)^3/10^22⌋₊) :
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have cp:0<c:=by positivity
  have bp:0<B:=by dsimp only [B];rw [rn];positivity
  have eq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  have fee : c*g^2=1 := by dsimp only [c,g];field_simp
  have gam : p.R*g=p.γ:=by dsimp only [g];field_simp
  have gpos:0<g:=div_pos gp rp
  have tu:(T:ℝ)≤c^3/10^22:=(Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  rw [←eq]
  by_cases mid:B≤c^16
  · exact five hn (by linarith only [large] : 100000≤c) gpos fee rp gam bp mid ep small acc T
      (tu.trans (div_le_self (by positivity) (by norm_num)))
  have c1:1≤c:=by linarith only [large]
  have capStep:ThermalResolution.heat (Shooting.resolution c c)≤c^16:=by
    have l:1+Real.log c≤c:=by linarith only [Real.log_le_sub_one_of_pos cp]
    calc
      _≤10^152*c^2*c*(1+Real.log c):=heatUpper large le_rfl
      _≤c^2*c^2*c*c:=by
        have bound:=pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)^100) large 2
        gcongr <;> linarith only [bound,Real.log_nonneg c1]
      _=c^6:=by ring
      _≤c^16:=pow_le_pow_right₀ c1 (by decide)
  have gap:5*p.ε<1/c^4:=by
    have e:5<c^16:=(by linarith only [large] : 5<c).trans_le (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [large] : 1≤c) (show 1≤16 by decide))
    rw [lt_div_iff₀ (pow_pos cp _)]
    have q:=mul_lt_mul_of_pos_right e (mul_pos ep (pow_pos cp 4))
    change p.ε*c^20≤1 at acc
    nlinarith only [q,acc]
  rw [eq]
  exact highAtSize hn rp gp large le_rfl η rate T (by change T≤⌊c*c^2/10^22⌋₊;rwa [show c*c^2=c^3 by ring])
    (capStep.trans (le_of_not_ge mid)) (gap.trans_le (le_max_left _ _))

end
end LongTails.Proofs.SeparableLogisticNestedPair
