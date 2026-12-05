import LongTails.Proofs.SeparableLogisticFourthReturn

namespace LongTails.Proofs.SeparableLogisticFourthAngles

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma oblique (x y z V r : E) {a b f τ P : ℝ}
    (an : 0≤a) (bn : 0≤b) (fl : 99/100≤f) (tn : 0≤τ) (pn : 0≤P)
    (cold : ‖r‖≤τ) (mix : V=a • x+b • y+f • z+r)
    (xu : ‖x‖≤1) (yu : ‖y‖≤1) (zu : ‖z‖≤1)
    (price : a+b+max 0 (-⟪x,y⟫)≤2*P) (weak : ⟪x,y⟫≤τ)
    (total : 3-‖x+y+z‖^2≤P)
    (ci : ⟪V,x⟫≤τ) (cj : ⟪V,y⟫≤τ+max 0 (-⟪x,y⟫)/2) :
    -(10*P+10*τ)≤⟪x,y⟫ ∧ -(10*P+10*τ)≤⟪x,z⟫ ∧ -(10*P+10*τ)≤⟪y,z⟫ := by
  let β:=max 0 (-⟪x,y⟫)
  have nβ : 0≤β := le_max_left _ _
  have bad : -⟪x,y⟫≤β := le_max_right _ _
  change a+b+β≤2*P at price
  have term (u v : E) (hu : ‖u‖≤1) (hv : ‖v‖≤1) : -1≤⟪u,v⟫ := by
    have ip:=(abs_le.mp (abs_real_inner_le_norm u v)).1
    nlinarith only [ip,mul_le_mul hu hv (norm_nonneg _) zero_le_one]
  have residual (u : E) (hu : ‖u‖≤1) : -τ≤⟪r,u⟫ := by
    have ip:=(abs_le.mp (abs_real_inner_le_norm r u)).1
    linarith only [ip,cold,mul_le_mul_of_nonneg_left hu (norm_nonneg r)]
  have pay (u : E) (unit : ‖u‖≤1) (score : ⟪V,u⟫≤τ+β/2) : ⟪z,u⟫≤4*P+3*τ := by
    rw [mix] at score
    simp only [inner_add_left,real_inner_smul_left] at score
    by_contra! no
    have pos : 0≤⟪z,u⟫ := by linarith only [no,pn,tn]
    nlinarith only [score,residual u unit,mul_le_mul_of_nonneg_left (term x u xu unit) an,
      mul_le_mul_of_nonneg_left (term y u yu unit) bn,mul_le_mul_of_nonneg_right fl pos,no,price,nβ,pn,tn]
  have px:=pay x xu (by linarith only [ci,nβ])
  have py:=pay y yu cj
  rw [show ⟪z,x⟫=⟪x,z⟫ from real_inner_comm _ _] at px
  rw [show ⟪z,y⟫=⟪y,z⟫ from real_inner_comm _ _] at py
  rw [norm_add_sq_real (x+y) z,norm_add_sq_real x y,inner_add_left] at total
  have hi (u : E) (h : ‖u‖≤1) : ‖u‖^2≤1 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]
  constructor
  · linarith only [bad,an,bn,price,pn,tn]
  · constructor <;> linarith only [total,hi x xu,hi y yu,hi z zu,weak,px,py,pn,tn]

end LongTails.Proofs.SeparableLogisticFourthAngles
