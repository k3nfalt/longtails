import LongTails.Proofs.SeparableLogisticFourthMixture

namespace LongTails.Proofs.SeparableLogisticFourthDebit

open scoped RealInnerProductSpace
open SeparableLogisticFourthSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma physical (x y z V w r : E) {a b f v A τ : ℝ}
    (an : 0≤a) (bn : 0≤b) (fl : 99/100≤f) (fu : f≤1) (sum : a+b+f+v=1)
    (cold : ‖r‖≤v) (small : v≤τ) (mix : V=a • x+b • y+f • z+r)
    (xu : ‖x‖≤1) (yu : ‖y‖≤1) (zu : ‖z‖≤1) (vu : ‖V‖≤1)
    (ap : 0<A) (au : A≤4) (tn : 0≤τ)
    (fx : 0≤⟪w,x⟫) (fy : 0≤⟪w,y⟫) (fz : 0≤⟪w,z⟫)
    (left : 9/10≤‖x‖^2+⟪x,y⟫) (right : 9/10≤‖y‖^2+⟪x,y⟫)
    (weak : ⟪x,y⟫≤τ) (work : 2*f*⟪w,z⟫≤A*(1-‖V‖^2)+τ)
    (touch : (⟪w,x⟫+⟪w,y⟫)/A+⟪V,x⟫+⟪V,y⟫≤τ+max 0 (-⟪x,y⟫)/2) :
    let D:=3-‖x+y+z‖^2
    0≤D+10*τ ∧ a+b+max 0 (-⟪x,y⟫)≤2*(D+10*τ) ∧ ⟪w,x⟫+⟪w,y⟫+⟪w,z⟫≤100*(D+10*τ)+20*τ ∧
    (∀ u:E,u=x ∨ u=y ∨ u=z → -(4*(D+10*τ))≤⟪x+y+z,u⟫) := by
  classical
  intro D
  let T:=(⟪w,x⟫+⟪w,y⟫)/A
  let β:=max 0 (-⟪x,y⟫)
  have bad : 0≤β := le_max_left _ _
  have Tn : 0≤T := div_nonneg (add_nonneg fx fy) ap.le
  have weak' : ⟪x,y⟫≤τ-β := by
    dsimp only [β];rcases le_total 0 (-⟪x,y⟫) with le|le
    · rw [max_eq_right le];linarith only [tn]
    · rwa [max_eq_left le,sub_zero]
  have ident : D=(1-‖x‖^2)+(1-‖y‖^2)+(1-‖z‖^2)-2*(⟪x,y⟫+(⟪z,x⟫+⟪z,y⟫)) := by
    dsimp only [D];rw [norm_add_sq_real (x+y) z,norm_add_sq_real x y,inner_add_left,
      real_inner_comm z x,real_inner_comm z y];ring
  have residual u (hu : ‖u‖≤1) : -τ≤⟪r,u⟫ := by
    have g:=(abs_le.mp (abs_real_inner_le_norm r u)).1
    linarith only [g,mul_le_mul_of_nonneg_left hu (norm_nonneg r),cold,small]
  have raw := touch
  change T+⟪V,x⟫+⟪V,y⟫≤τ+β/2 at raw
  rw [mix] at raw
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at raw
  rw [show ⟪y,x⟫=⟪x,y⟫ from real_inner_comm _ _] at raw
  have touch' : T+f*(⟪z,x⟫+⟪z,y⟫)+a*(1-(1-‖x‖^2)+⟪x,y⟫)+b*(1-(1-‖y‖^2)+⟪x,y⟫)≤3*τ+β/2 := by
    linarith only [raw,residual x xu,residual y yu]
  have deficit (u : E) (hu : ‖u‖≤1) : 0≤1-‖u‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg u) hu 2]
  have dx:=deficit x xu
  have dy:=deficit y yu
  have dz:=deficit z zu
  have price:=SeparableLogisticFourthPrice.joint dx dy dz an bn Tn bad tn fl fu weak'
    (by linarith only [left]) (by linarith only [right]) ident touch'
  have kn : 0≤D+10*τ := by linarith only [price,dx,dy,dz,an,bn,Tn,bad]
  have corr := SeparableLogisticFourthMixture.radial_loss x y z V r an bn fu sum cold mix xu yu zu vu
  have xy : ⟪w,x⟫+⟪w,y⟫≤4*T := by
    have h:=mul_le_mul_of_nonneg_right au Tn
    rwa [show A*T=⟪w,x⟫+⟪w,y⟫ by dsimp only [T];field_simp] at h
  have drift:=mul_le_mul_of_nonneg_right au (deficit V vu)
  have charge:=mul_le_mul_of_nonneg_right fl fz
  change _ ∧ a+b+β≤_ ∧ _
  refine ⟨kn,by linarith only [price,dx,dy,dz,bad,Tn],by nlinarith only [xy,work,charge,drift,corr,price,small,tn,dx,dy,dz,an,bn,Tn,bad,kn],?_⟩
  intro u mem
  have X:=separate x y z yu zu
  have Y:=separate y x z xu zu
  have Z:=separate z x y xu yu
  rw [←add_assoc] at X
  rw [←add_assoc,add_comm y x] at Y
  rw [add_comm z (x+y)] at Z
  change -(D+(1-‖x‖^2))/2≤_ at X
  change -(D+(1-‖y‖^2))/2≤_ at Y
  change -(D+(1-‖z‖^2))/2≤_ at Z
  rcases mem with rfl|rfl|rfl <;> linarith only [X,Y,Z,price,Tn,bad,an,bn,dx,dy,dz,tn,kn]

end LongTails.Proofs.SeparableLogisticFourthDebit
