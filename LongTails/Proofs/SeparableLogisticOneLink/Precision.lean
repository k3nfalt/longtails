import LongTails.Proofs.SeparableLogisticOneLink.Execution

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
noncomputable section

private lemma tune {c E : ℝ} (large : (10:ℝ)^110≤c) (positive : 0<E)
    (heat : 10^190*c^3*E≤1) :
    let s:=Real.sqrt (c/E)
    let j:=min (c/10^9) (s/(10^80*c^2))
    10^15≤j ∧ 10^9*j≤c ∧ E*c^3*j^2≤1/10^160 ∧
      min (c^3/10^31) (s/10^102)≤j*c^2/10^22 := by
  intro s j
  have cp:0<c:=by linarith only [large]
  have sp:0≤s:=Real.sqrt_nonneg _
  have sq:s^2*E=c:=(eq_div_iff positive.ne').mp (Real.sq_sqrt (div_nonneg cp.le positive.le))
  have den:0<(10:ℝ)^80*c^2:=by positivity
  have scale:(10:ℝ)^15≤s/(10^80*c^2):=by
    apply (le_div_iff₀ den).mpr
    by_contra! bad
    have comp:=mul_self_lt_mul_self sp bad
    have mult:=mul_lt_mul_of_pos_right comp positive
    have allowed:=mul_le_mul_of_nonneg_right heat cp.le
    nlinarith only [sq,mult,allowed]
  have lower:(10:ℝ)^15≤j:=le_min (by linarith only [large]) scale
  have jp:0≤j:=by linarith only [lower]
  have fit:j≤c/10^9:=min_le_left _ _
  have limit:j*(10^80*c^2)≤s:=(le_div_iff₀ den).mp (min_le_right _ _)
  have cost:=pow_le_pow_left₀ (mul_nonneg jp den.le) limit 2
  have paid:=mul_le_mul_of_nonneg_right cost positive.le
  have heat':E*c^3*j^2≤1/10^160:=by
    apply le_of_mul_le_mul_right (a:=c) _ cp
    nlinarith only [paid,sq]
  refine ⟨lower,by linarith only [fit],heat',?_⟩
  rcases le_total (c/10^9) (s/(10^80*c^2)) with lim|lim
  · dsimp only [j]
    rw [min_eq_left lim]
    exact (min_le_left _ _).trans (by ring_nf;exact le_rfl)
  · dsimp only [j]
    rw [min_eq_right lim]
    apply (min_le_right _ _).trans
    apply le_of_eq
    field_simp

lemma precision {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (small:p.ε<Real.log 2)
    (η:ℝ) (rate:0<η) (T:ℕ) (tp:0<T) :
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    T≤(if (p.n:ℕ)=5 ∧ 10^110≤c ∧ 10^190*c^3*E≤1 then
          ⌊min (c^3/10^31) (Real.sqrt (c/E)/10^102)⌋₊ else 0) →
    ∃ I:Instance p, ∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  intro c E budget
  split at budget
  next ok=>
    obtain ⟨hn,large,heat⟩:=ok
    have cp:0<c:=by linarith only [large]
    have logp:=Real.log_nonneg (show 1≤c by linarith only [large])
    have pos:0<E:=mul_pos ep (by linarith only [logp])
    obtain ⟨wide,fit,acc,cap⟩:=tune large pos heat
    let j:=min (c/10^9) (Real.sqrt (c/E)/(10^80*c^2))
    have charge:p.ε*c^3*j^2*(1+Real.log c)≤1/10^160:=by
      change E*c^3*j^2≤_ at acc
      dsimp only [E] at acc
      linarith only [acc,show p.ε*c^3*j^2*(1+Real.log c)=p.ε*(1+Real.log c)*c^3*j^2 by ring]
    have bound:(T:ℝ)≤j*c^2/10^22:=(Nat.cast_le.mpr budget).trans ((Nat.floor_le
      (le_min (by positivity) (by positivity) : 0≤min (c^3/10^31) (Real.sqrt (c/E)/10^102))).trans cap)
    exact allStep hn rp gp ep small rfl large wide fit charge η rate T tp bound
  next=>omega

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
