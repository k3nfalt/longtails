import LongTails.Proofs.SeparableLogisticMixedWalk
import LongTails.Proofs.SeparableLogisticMixedEpoch
import LongTails.Proofs.SeparableLogisticCenteredInverse
import LongTails.Proofs.SeparableLogisticMixedRows
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticModerateHorizon
import LongTails.Proofs.SeparableLogisticMixedData
import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.Proofs.SeparableLogisticOrthogonalDelay
import LongTails.Proofs.SeparableLogisticVariablePadding
import LongTails.Proofs.SeparableLogisticRelayPadding

namespace LongTails.Proofs.SeparableLogisticThermalCold

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

set_option exponentiation.threshold 1024 in
lemma hard {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (hn:4≤(p.n:ℕ))
    {c H η:ℝ} (room:c≤(p.R/p.γ)^2) (scale:p.ε*H^2=1) (fine:2^514≤H)
    (hc:H≤c) (hp:0<η) (temp:η*p.R^2≤c/10^26)
    (T:ℕ) (cost:(T:ℝ)≤c*H/10^45):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  have h4:100≤H:=(by norm_num : (100:ℝ)≤2^514).trans fine
  have hh:0<H:=by linarith only [h4]
  have cp:0<c:=hh.trans_le hc
  have ch:0≤c*H:=mul_nonneg cp.le hh.le
  by_cases far:10^27*H≤c
  · exact SeparableLogisticRelayPadding.cold_of_room rp gp ep hn room scale fine far hp temp T (by linarith only [cost,ch])
  let v:=c-1
  have big:4≤c:=by linarith only [hc,h4]
  have v1:1≤v:=by dsimp only [v];linarith only [big]
  have pr:2*p.ε<log 2:=by
    have t:=mul_self_le_mul_self (by norm_num : (0:ℝ)≤100) h4
    nlinarith only [scale,mul_le_mul_of_nonneg_left t ep.le,log_two_gt_d9]
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3<(p.n:ℕ);omega) rp gp ep v v1
    (by change c-1+1≤_;linarith only [room]) η hp T
  dsimp only
  intro I α al au
  let q:Params:=⟨3,2*p.ε,p.R/sqrt v,p.R⟩
  let g:=1/sqrt v
  let b:=sqrt (1-g^2)
  let B:=α*p.R^2/3
  have vp:=zero_lt_one.trans_le v1
  have root:=sq_sqrt vp.le
  have rz:=sqrt_pos.mpr vp
  have gpos:0<g:=one_div_pos.mpr rz
  have eq:(c-1)*g^2=1:=by dsimp only [g];rw [div_pow,one_pow,root];change v*(1/v)=1;field_simp
  have g2:c*g^2≤2:=by nlinarith only [eq,mul_le_mul_of_nonneg_right big (sq_nonneg g)]
  have gb:g^2≤1/2:=by nlinarith only [eq,mul_le_mul_of_nonneg_right big (sq_nonneg g)]
  have bp:0<b:=sqrt_pos.mpr (by linarith only [gb])
  have sb:=sq_sqrt (by linarith only [gb] : 0≤1-g^2)
  change b^2=_ at sb
  have gb':g≤b:=(sq_le_sq₀ gpos.le bp.le).mp (by linarith only [gb,sb])
  have ap:0<α:=(half_pos hp).trans_le al
  have Bp:0<B:=by dsimp only [B];positivity
  have tB:3*B≤η*p.R^2:=by dsimp only [B];linarith only [mul_le_mul_of_nonneg_right au (sq_nonneg p.R)]
  have bs:B*g^2≤1:=by
    apply (mul_le_mul_iff_left₀ cp).mp
    nlinarith only [mul_le_mul_of_nonneg_left g2 Bp.le,temp,tB,cp]
  have bH:B≤10*H:=by linarith only [lt_of_not_ge far,tB,temp,hh]
  have small:B*g^2*T≤H^2/10000:=by
    have z:=mul_le_mul_of_nonneg_right cost (mul_nonneg Bp.le (sq_nonneg g))
    have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g2 Bp.le) hh.le
    nlinarith only [z,e,mul_le_mul_of_nonneg_right bH hh.le,sq_nonneg H]
  have ee:exp (B*g^2)≤3:=(exp_le_exp.mpr bs).trans exp_one_lt_three.le
  have h2:10000≤H^2:=by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤100) h4]
  have bill:6*p.ε*(1+exp (B*g^2)+16*B*g^2*T)<1:=by
    nlinarith only [mul_le_mul_of_nonneg_left ee ep.le,mul_le_mul_of_nonneg_left small ep.le,
      mul_le_mul_of_nonneg_left h2 ep.le,scale]
  obtain ⟨J,fail⟩:=SeparableLogisticOrthogonalDelay.three (p:=q) (k:=2) (by decide) rfl gpos bp gb'
    (by linarith only [sb]) rp (by dsimp only [q,g];ring) Bp (by dsimp only [q];positivity) pr T
    (by change 3*(2*p.ε)*(1+exp (B*g^2)+16*B*g^2*T)<1;linarith only [bill])
  have eta:B*(q.n:ℝ)/q.R^2=α:=by change α*p.R^2/3*3/p.R^2=α;field_simp
  exact ⟨J,eta ▸ fail T le_rfl⟩

end LongTails.Proofs.SeparableLogisticThermalCold
