import LongTails.Proofs.SeparableLogisticRelay.AdjustableParameters
import LongTails.Proofs.SeparableLogisticRelay.CollisionGeometry
namespace LogisticUniformCollision.HighWarm
open Real Set Adjustable Param LongTails.Proofs.SeparableLogisticMixedRows
noncomputable def fixed (c u:ℝ):=axes c (129/100) u
lemma private_diff {c u v:ℝ} (up:0<u) (vp:0<v) (cu:100≤c*u) (cv:100≤c*v):
    |(fixed c u).s-(fixed c v).s|≤|u-v|/100:=by
  let K:ℝ:=(1+3/4+2*(129/100))^2
  have eu:c*u-2≠0:=by linarith only [cu]
  have ev:c*v-2≠0:=by linarith only [cv]
  have form (x:ℝ) (xp:0<x) (pos:c*x-2≠0):(fixed c x).s=K*x/(c*x-2):=by
    change K/(c-2/x)=_;field_simp [xp.ne',pos]
  have id:((fixed c u).s-(fixed c v).s)*((c*u-2)*(c*v-2))= -(2*K*(u-v)):=by
    have h1:(fixed c u).s*(c*u-2)=K*u:=by rw [form u up eu,div_mul_cancel₀ _ eu]
    have h2:(fixed c v).s*(c*v-2)=K*v:=by rw [form v vp ev,div_mul_cancel₀ _ ev]
    linear_combination (c*v-2)*h1-(c*u-2)*h2
  have D:9604≤(c*u-2)*(c*v-2):=by
    have t:=mul_le_mul (show 98≤c*u-2 by linarith only [cu]) (show 98≤c*v-2 by linarith only [cv]) (by norm_num) (by linarith only [cu] : 0≤c*u-2)
    nlinarith only [t]
  have q:=congrArg abs id
  rw [abs_mul,abs_of_nonneg (by linarith only [D] : 0≤(c*u-2)*(c*v-2)),abs_neg,abs_mul,abs_of_nonneg (by dsimp [K];norm_num : 0≤2*K)] at q
  dsimp [K] at q
  nlinarith only [q,mul_le_mul_of_nonneg_left D (abs_nonneg ((fixed c u).s-(fixed c v).s)),abs_nonneg (u-v)]
end LogisticUniformCollision.HighWarm
