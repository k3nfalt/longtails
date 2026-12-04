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
lemma tap_slope {c M u v:ℝ} (up:0<u) (vp:0<v) (cu:100≤c*u) (cv:100≤c*v) (mp:100≤M):
    M*|u-v|/2≤|pulse c (129/100) M u-pulse c (129/100) M v|:=by
  have differ:=private_diff up vp cu cv
  have p:0≤M:=by linarith only [mp]
  let r:=pulse c (129/100) M u-pulse c (129/100) M v
  have eq:r-M*((fixed c u).s-(fixed c v).s)=(M*(333/100)*(29/100)-(129/100)/8)*(u-v):=by dsimp only [r,pulse,fixed,axes,Frame.K,Frame.b];ring
  have price:0≤M*(333/100)*(29/100)-(129/100)/8:=by nlinarith only [mp]
  have t:=abs_sub r (M*((fixed c u).s-(fixed c v).s))
  rw [eq,abs_mul,abs_of_nonneg price,abs_mul,abs_of_nonneg p] at t
  change M*|u-v|/2≤|r|
  nlinarith only [t,mul_le_mul_of_nonneg_left differ p,mul_le_mul_of_nonneg_right mp (abs_nonneg (u-v)),abs_nonneg (u-v)]
lemma grams {c u v:ℝ} (up:0<u) (vp:0<v) (cu:100≤c*u) (cv:100≤c*v):
    ∀i j,|gram (lift (fixed c u)) i j-gram (lift (fixed c v)) i j|≤6*|u-v|:=by
  intro i j
  let U:=fixed c u;let V:=fixed c v
  have diff:=private_diff up vp cu cv
  have d (x:ℝ):(lift (fixed c x)).d=3/4-((129/100)+3/4)*x:=by dsimp only [lift,fixed,axes,Frame.a,Frame.b,LongTails.Proofs.SeparableLogisticMixedEpoch.Frame.d,LongTails.Proofs.SeparableLogisticMixedEpoch.Frame.m];ring
  have z (x:ℝ):(lift (fixed c x)).z=(3/4)^2+2*(129/100)*(3/4+129/100)*x+(fixed c x).s:=by dsimp only [lift,fixed,axes,Frame.a,Frame.b,LongTails.Proofs.SeparableLogisticMixedEpoch.Frame.z,LongTails.Proofs.SeparableLogisticMixedEpoch.Frame.m];ring
  have ag:|(lift (fixed c u)).a-(lift (fixed c v)).a|=|u-v|:=by change |1-u-(1-v)|=|u-v|;rw [show 1-u-(1-v)= -(u-v) by ring,abs_neg]
  have bg:|(lift (fixed c u)).b-(lift (fixed c v)).b|=(129/100)*|u-v|:=by
    change |3/4+129/100*u-(3/4+129/100*v)|=_
    rw [show 3/4+129/100*u-(3/4+129/100*v)=(129/100)*(u-v) by ring,abs_mul,abs_of_pos (by norm_num : 0<(129/100:ℝ))]
  have dg:|(lift (fixed c u)).d-(lift (fixed c v)).d|≤6*|u-v|:=by
    rw [d,d,show 3/4-(129/100+3/4)*u-(3/4-(129/100+3/4)*v)= -((129/100+3/4)*(u-v)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : 0<(129/100:ℝ)+3/4)]
    linarith only [abs_nonneg (u-v)]
  have zg:|(lift (fixed c u)).z-(lift (fixed c v)).z|≤6*|u-v|:=by
    rw [z,z,show (3/4:ℝ)^2+2*(129/100)*(3/4+129/100)*u+(fixed c u).s-((3/4)^2+2*(129/100)*(3/4+129/100)*v+(fixed c v).s)=
      2*(129/100)*(3/4+129/100)*(u-v)+((fixed c u).s-(fixed c v).s) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (show 0<(2:ℝ)*(129/100)*(3/4+129/100) by norm_num)]
    linarith only [diff,abs_nonneg (u-v)]
  have nag:|-(lift (fixed c u)).a- -(lift (fixed c v)).a|≤6*|u-v|:=by
    rw [neg_sub_neg,abs_sub_comm,ag];linarith only [abs_nonneg (u-v)]
  have nbg:|-(lift (fixed c u)).b- -(lift (fixed c v)).b|≤6*|u-v|:=by
    rw [neg_sub_neg,abs_sub_comm,bg];linarith only [abs_nonneg (u-v)]
  have diagonal:|(1:ℝ)-1|≤6*|u-v|:=by rw [sub_self,abs_zero];positivity
  fin_cases i <;> fin_cases j <;> first | exact nag | exact nbg | exact dg | exact zg | exact diagonal
end LogisticUniformCollision.HighWarm
