import LongTails.Proofs.SeparableLogisticNestedPair.VariableHorizon
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
noncomputable section

lemma twoPrice {p:Params} (hn:5<(p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    {c v:ℝ} (price:(p.R/p.γ)^2=c) (large:(10:ℝ)^100≤v) (room:v≤c/2)
    (risk:10^152*p.ε*v^3≤1) (trade:10^152*p.ε*v^6*(1+Real.log v)≤c)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) (cap:T≤⌊v^3/10^22⌋₊) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  have vp:0<v:=by linarith only [large]
  have v1:1≤v:=by linarith only [large]
  have ts:(T:ℝ)≤v^3/10^22:=(Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  have cut:2*p.ε<Real.log 2:=by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) v1) ep.le,risk,Real.log_two_gt_d9]
  let A:=ThermalResolution.heat (Shooting.resolution v v)
  let h:=η*p.R^2/5
  by_cases hot:2*A≤h
  · apply SeparableLogisticVariablePadding.realize 5 (by decide) hn rp gp ep v v1
      (by rw [price];linarith only [room,v1]) η pos T
    dsimp only
    intro _ α lo _
    let q:Params:=⟨5,2*p.ε,p.R/Real.sqrt v,p.R⟩
    have qg:0<q.γ:=div_pos rp (Real.sqrt_pos.mpr vp)
    have qc:(q.R/q.γ)^2=v:=by
      change (p.R/(p.R/Real.sqrt v))^2=v
      rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ rp.ne',Real.sq_sqrt vp.le]
    have heat:ThermalResolution.heat (Shooting.resolution ((q.R/q.γ)^2) v)≤α*q.R^2/(q.n:ℝ):=by
      rw [qc];change A≤α*p.R^2/5;dsimp only [h] at hot
      nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg p.R),hot]
    have gap:5*q.ε<1/(Shooting.resolution ((q.R/q.γ)^2) v):=by
      rw [qc];dsimp only [Shooting.resolution]
      rw [lt_div_iff₀ (by positivity)]
      change 5*(2*p.ε)*(10^150*v^2*v)<1
      nlinarith only [risk]
    have limit:T≤⌊(q.R/q.γ)^2*v^2/10^22⌋₊:=by rw [qc,show v*v^2=v^3 by ring];exact cap
    obtain ⟨D,H⟩:=highAtSize (p:=q) rfl rp qg large qc.ge α (by linarith only [lo,pos]) T limit heat (gap.trans_le (le_max_right _ _))
    exact ⟨D,H T le_rfl⟩
  · let C:=c/2
    have C1:1≤C:=v1.trans room
    have Cp:0<C:=zero_lt_one.trans_le C1
    apply SeparableLogisticVariablePadding.realize 5 (by decide) hn rp gp ep C C1
      (by rw [price];change c/2+1≤c;change 1≤c/2 at C1;linarith only [C1]) η pos T
    dsimp only
    intro _ α lo hi
    let q:Params:=⟨5,2*p.ε,p.R/Real.sqrt C,p.R⟩
    let g:=(Real.sqrt C)⁻¹
    let B:=α*p.R^2/5
    have gp':0<g:=inv_pos.mpr (Real.sqrt_pos.mpr Cp)
    have gc:C*g^2=1:=by dsimp only [g];rw [inv_pow,Real.sq_sqrt Cp.le,mul_inv_cancel₀ Cp.ne']
    have hg:q.R*g=q.γ:=by change p.R*(Real.sqrt C)⁻¹=p.R/Real.sqrt C;rw [div_eq_mul_inv]
    have ap:0<α:=by linarith only [lo,pos]
    have bp:0<B:=by dsimp [B];positivity
    have step:B*(q.n:ℝ)/q.R^2=α:=by change (α*p.R^2/5)*5/p.R^2=α;field_simp
    have Bu:B≤2*A:=by
      dsimp only [B,h] at *
      linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg p.R),not_le.mp hot]
    have tu:(T:ℝ)≤C^3:=(ts.trans (div_le_self (by positivity) (by norm_num))).trans
      (pow_le_pow_left₀ vp.le room 3)
    have e3:p.ε*v^3≤1:=by
      nlinarith only [risk]
    have te:(T:ℝ)*p.ε≤1/10^22:=by nlinarith only [mul_le_mul_of_nonneg_right ts ep.le,e3]
    have β:(T:ℝ)*p.ε*B≤2*c/10^22:=by
      have a:=mul_le_mul (mul_le_mul_of_nonneg_right ts ep.le) (Bu.trans (mul_le_mul_of_nonneg_left (heatUpper large (le_refl v)) (by norm_num))) bp.le (mul_nonneg (by positivity) ep.le)
      nlinarith only [a,trade]
    have cg:c*g^2=2:=by change c/2*g^2=1 at gc;linarith only [gc]
    have total:(T:ℝ)*q.ε*(1+2*B*g^2)≤1/10000:=by
      change (T:ℝ)*(2*p.ε)*(1+2*B*g^2)≤_
      nlinarith only [mul_le_mul_of_nonneg_right β (sq_nonneg g),te,cg]
    obtain ⟨D,H⟩:=fiveAtStep (p:=q) rfl (by change 100000≤c/2;linarith only [large,room] : 100000≤C) gp' gc rp hg bp
      (mul_pos (by norm_num) ep) cut T tp tu total
    rw [step] at H
    exact ⟨D,H T le_rfl⟩
end
end LongTails.Proofs.SeparableLogisticNestedPair
