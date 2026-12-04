import LongTails.Proofs.SeparableLogisticSingleHelperReserve
import LongTails.Proofs.SeparableLogisticFourRepresentatives
import LongTails.Proofs.SeparableLogisticThreePlaneTangent

namespace LongTails.Proofs.SeparableLogisticFourContactScores

open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pulse (w v x y:E) {A e δ:ℝ} (ap:0<A) (au:A≤δ) (en:0≤e) (eu:e≤1/4)
    (xn:‖x‖≤1) (yn:‖y‖≤1) (vn:‖v‖≤1) (wx:0≤⟪w,x⟫) (wy:0≤⟪w,y⟫)
    (ρ:⟪x,y⟫≤e) (xi:⟪w+A • v,x⟫≤e*A) (yj:⟪w+A • v,y⟫≤(e+max 0 (-⟪x,y⟫)/2)*A)
    (energy:2*⟪w,v⟫≤A*(1-‖v‖^2+e)) :
    let D:=3+6*e-‖v+(x+y)‖^2
    0≤D ∧ max 0 (-⟪x,y⟫)≤D ∧ 1-‖v‖^2≤D ∧ 1-‖x‖^2≤D ∧ 1-‖y‖^2≤D ∧
    -D≤⟪v,x⟫ ∧ -D≤⟪v,y⟫ ∧ ⟪v,x⟫≤e ∧ ⟪v,y⟫≤e+D/2 ∧
    ⟪w,v+(x+y)⟫≤4*δ ∧ ⟪w,v+(x+y)⟫≤5*A*(D+e) ∧ ⟪w,x⟫≤2*A*(D+e) ∧ ⟪w,y⟫≤2*A*(D+e) := by
  intro D
  rw [inner_add_left,real_inner_smul_left] at xi yj
  have vx : ⟪v,x⟫≤e := (mul_le_mul_iff_right₀ ap).mp (by linarith only [xi,wx,mul_comm A ⟪v,x⟫])
  have vy : ⟪v,y⟫≤e+max 0 (-⟪x,y⟫)/2 := (mul_le_mul_iff_right₀ ap).mp (by linarith only [yj,wy,mul_comm A ⟪v,y⟫])
  obtain ⟨dn,angle,deg,dx,dy,lx,ly⟩:=SeparableLogisticSingleHelperReserve.gram x y v en xn yn vn ρ vx vy (rfl:D=_)
  have bound (z:E) (zn:‖z‖≤1) (r:E) (rn:‖r‖≤1) : -1≤⟪z,r⟫ := by
    have dot:=(abs_le.mp (abs_real_inner_le_norm z r)).1
    nlinarith only [dot,mul_le_mul zn rn (norm_nonneg _) zero_le_one]
  have bu : max 0 (-⟪x,y⟫)≤1:=max_le zero_le_one (by linarith only [bound x xn y yn])
  have ax:=mul_le_mul_of_nonneg_left lx ap.le
  have ay:=mul_le_mul_of_nonneg_left ly ap.le
  have d:=mul_le_mul_of_nonneg_left angle ap.le
  have vv:=mul_le_mul_of_nonneg_left deg ap.le
  have ae:=mul_nonneg ap.le en
  have ad:=mul_nonneg ap.le dn
  refine ⟨dn,angle,deg,dx,dy,lx,ly,vx,by linarith only [vy,angle],?_,?_,?_,?_⟩
  · rw [inner_add_right,inner_add_right]
    nlinarith only [energy,xi,yj,au,ap.le,mul_le_mul_of_nonneg_left eu ap.le,
      mul_le_mul_of_nonneg_left (bound v vn x xn) ap.le,mul_le_mul_of_nonneg_left (bound v vn y yn) ap.le,
      mul_le_mul_of_nonneg_left bu ap.le,mul_nonneg ap.le (sq_nonneg ‖v‖)]
  · rw [inner_add_right,inner_add_right];nlinarith only [energy,xi,yj,ax,ay,d,vv,ae,ad]
  · nlinarith only [xi,ax,ae,ad]
  · nlinarith only [yj,ay,d,ae,ad]

lemma last_score (w v x y k z:E) {a b l o A D e:ℝ} (ap:0≤A) (an:0≤a) (bn:0≤b) (lp:1/2≤l) (on:0≤o)
    (vz:v=a • x+b • y+l • k+o • z) (f₁:0≤⟪w,x⟫) (f₂:0≤⟪w,y⟫) (f₃:0≤⟪w,k⟫) (f₄:0≤⟪w,z⟫)
    (deg:1-‖v‖^2≤D) (energy:2*⟪w,v⟫≤A*(1-‖v‖^2+e)) : ⟪w,k⟫≤A*(D+e) := by
  rw [vz,inner_add_right,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right] at energy
  rw [←vz] at energy
  nlinarith only [energy,mul_nonneg an f₁,mul_nonneg bn f₂,mul_nonneg on f₄,mul_le_mul_of_nonneg_right lp f₃,
    mul_le_mul_of_nonneg_left deg ap]

end LongTails.Proofs.SeparableLogisticFourContactScores
