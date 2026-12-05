import LongTails.Proofs.SeparableLogisticNestedPair.FiveLower
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
noncomputable section

lemma fivePadded {p:Params} (hn:5<(p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    (large:2*(10:ℝ)^100≤(p.R/p.γ)^2) (acc:p.ε*((p.R/p.γ)^2)^20≤1)
    (η:ℝ) (rate:0<η) (T:ℕ) (cap:T≤⌊((p.R/p.γ)^2)^3/10^23⌋₊) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  let c:=(p.R/p.γ)^2
  let C:=c/2
  change 2*(10:ℝ)^100≤c at large
  change p.ε*c^20≤1 at acc
  have largeC : (10:ℝ)^100≤C:=by dsimp only [C];linarith only [large]
  have Cpos:0<C:=by linarith only [largeC]
  have cp:0<c:=by linarith only [large]
  apply SeparableLogisticVariablePadding.realize 5 (by decide) hn rp gp ep C
    (by linarith only [largeC]) (by change c/2+1≤c;linarith only [large]) η rate T
  dsimp only
  intro _ α lo _
  let q : Params:=⟨5,2*p.ε,p.R/Real.sqrt C,p.R⟩
  have qg : 0<q.γ:=div_pos rp (Real.sqrt_pos.mpr Cpos)
  have qc : (q.R/q.γ)^2=C:=by
    change (p.R/(p.R/Real.sqrt C))^2=C
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ rp.ne',Real.sq_sqrt Cpos.le]
  have cl:4≤c^20:=by
    apply (by linarith only [large] : 4≤c).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [large] : 1≤c) (show 1≤20 by decide)
  have small : 2*p.ε<Real.log 2:=by linarith only [mul_le_mul_of_nonneg_left cl ep.le,acc,Real.log_two_gt_d9]
  have ea : q.ε*((q.R/q.γ)^2)^20≤1:=by
    rw [qc];change 2*p.ε*(c/2)^20≤1
    rw [div_pow];linarith only [acc,mul_nonneg ep.le (pow_nonneg cp.le 20)]
  have tu:T≤⌊((q.R/q.γ)^2)^3/10^22⌋₊:=by
    rw [qc];apply cap.trans (Nat.floor_mono ?_);change c^3/10^23≤(c/2)^3/10^22
    rw [div_pow];linarith only [pow_nonneg cp.le 3]
  obtain ⟨D,fail⟩:=fiveLower (p:=q) rfl rp qg (mul_pos (by norm_num) ep) small (qc ▸ largeC) ea α
    (by linarith only [rate,lo]) T tu
  exact ⟨D,fail T le_rfl⟩

lemma group_dominates {c : ℝ} {n : ℕ} (large : 2*(10:ℝ)^100≤c)
    (many : 2^30*((⌊c⌋₊-1:ℕ):ℝ)^4≤n) :
    c^3/10^23≤c*n/2^44 := by
  let k := ⌊c⌋₊-1
  have cp : 0<c:=by linarith only [large]
  have fl : 2≤⌊c⌋₊:=by apply Nat.le_floor;push_cast;linarith only [large]
  have ke : k+1=⌊c⌋₊:=by dsimp only [k];omega
  have kl : c/2≤(k:ℝ):=by
    have h:=Nat.lt_floor_add_one c
    rw [←ke,Nat.cast_add_one] at h
    linarith only [h,large]
  have kp : 1≤(k:ℝ):=by linarith only [kl,large]
  have nlow : c^2≤n := by
    have a:=pow_le_pow_left₀ (by positivity : 0≤c/2) kl 2
    have d:=pow_le_pow_right₀ kp (show 2≤4 by decide)
    change 2^30*(k:ℝ)^4≤n at many
    nlinarith only [a,d,many,pow_nonneg (by positivity : (0:ℝ)≤k) 4]
  have h:=mul_le_mul_of_nonneg_left nlow cp.le
  linarith only [show c^3≤c*n by nlinarith only [h],mul_nonneg cp.le (Nat.cast_nonneg n : 0≤(n:ℝ))]

end
end LongTails.Proofs.SeparableLogisticNestedPair
