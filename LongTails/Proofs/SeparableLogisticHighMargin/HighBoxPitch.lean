import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmSlope
namespace LogisticUniformCollision.HighBox
open Adjustable HighWarm Real Set
lemma pitch_delta {c M δ k:ℝ} (mp:100≤M) (dp:0<δ) (crow:100≤c*δ)
    (kval:k∈Icc (5/4:ℝ) (13/10)):
    |pulse c k M δ-pulse c (129/100) M δ|≤5*(M*δ)*|k-129/100|:=by
  let b:ℝ:=129/100;let den:=c-2/δ;let sep:=k-b
  have dn:0<den:=by apply (lt_sub_iff_add_lt).mpr; rw [zero_add,div_lt_iff₀ dp];linarith only [crow]
  have scale:δ*den=c*δ-2:=by dsimp only [den];field_simp [dp.ne']
  have eq:pulse c k M δ-pulse c b M δ=sep*(M*((4*(1+3/4)+4*(k+b))/den)+
      (2*(k+b)+3/4-2)*(M*δ)-δ/8):=by
    dsimp only [pulse,axes,Frame.K,Frame.b,sep,den,b];ring
  have coef:0≤M*((4*(1+3/4)+4*(k+b))/den) ∧ M*((4*(1+3/4)+4*(k+b))/den)≤M*δ/2:=by
    have num:0≤4*(1+3/4)+4*(k+b):=by dsimp only [b];linarith only [kval.1]
    have coef':(4*(1+3/4)+4*(k+b))/den≤δ/2:=(div_le_iff₀ dn).mpr (by dsimp only [b];nlinarith only [scale,crow,kval.2])
    constructor
    · exact mul_nonneg (by linarith only [mp]) (div_nonneg num dn.le)
    · nlinarith only [mul_le_mul_of_nonneg_left coef' (by linarith only [mp] : 0≤M)]
  have bounds:1≤2*(k+b)+3/4-2 ∧ 2*(k+b)+3/4-2≤4:=by dsimp only [b];constructor <;> linarith only [kval.1,kval.2]
  have paid:|M*((4*(1+3/4)+4*(k+b))/den)+(2*(k+b)+3/4-2)*(M*δ)-δ/8|≤5*(M*δ):=by
    rw [abs_le];constructor <;> nlinarith only [coef.1,coef.2,dp,mul_le_mul_of_nonneg_right mp dp.le,
      mul_le_mul_of_nonneg_right bounds.1 (mul_nonneg (by linarith only [mp] : 0≤M) dp.le),
      mul_le_mul_of_nonneg_right bounds.2 (mul_nonneg (by linarith only [mp] : 0≤M) dp.le)]
  change |pulse c k M δ-pulse c b M δ|≤_
  rw [eq,abs_mul];convert mul_le_mul_of_nonneg_left paid (abs_nonneg sep) using 1; ring
lemma tilt_delta {c M u v:ℝ} (up:0<u) (vp:0<v) (cu:100≤c*u) (cv:100≤c*v) (mp:100≤M):
    |(pulse c (129/100) M u-pulse c (129/100) M v)-M*(u-v)|≤M*|u-v|/16:=by
  have cent:=private_diff up vp cu cv
  let d:=u-v;let a:ℝ:=M*((333/100)*(29/100)-1)-(129/100)/8
  have id:pulse c (129/100) M u-pulse c (129/100) M v-M*(u-v)=
      M*((fixed c u).s-(fixed c v).s)+a*d:=by
    dsimp only [pulse,axes,Frame.K,Frame.b,a,d,fixed];ring
  rw [id];apply (abs_add_le ..).trans;rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [mp]:0≤M)]
  have ap:|a|≤M/25:=by dsimp only [a];rw [abs_le];constructor <;> linarith only [mp]
  nlinarith only [mul_le_mul_of_nonneg_left cent (by linarith only [mp]:0≤M),mul_le_mul_of_nonneg_right ap (abs_nonneg d),
    mul_nonneg (by linarith only [mp]:0≤M) (abs_nonneg d)]
end LogisticUniformCollision.HighBox
