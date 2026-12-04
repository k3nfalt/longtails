import LongTails.Proofs.SeparableLogisticFifthPath
import LongTails.Proofs.SeparableLogisticFourthContact

namespace LongTails.Proofs.SeparableLogisticThreePlaneTangent

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma tangent {n : ℕ} (x : Fin n → E) (u:E) {g B m θ δ:ℝ}
    (hx:∀ i,‖x i‖≤1) (sep:∀ i,g≤⟪u,x i⟫) (bp:0<B) (mp:0<m) (tp:0<θ) (dp:0<δ) (du:δ≤1/2)
    (size:(n:ℝ)*θ≤δ*m/8) (coal:1/(B*θ)≤δ*m/4) {s t T:ℕ} (st:s≤t) (late:t≤T)
    (ledger:2*(n:ℝ)*T/B≤δ*m^2) (fs:∀ i,0≤⟪point x B s,x i⟫) (ft:∀ i,0≤⟪point x B t,x i⟫)
    (mt:m≤∑ i,weight x B t i) (mt':m≤∑ i,weight x B (t+1) i)
    (floor:m≤total x B t-total x B s) (cap:total x B t-total x B s≤δ)
    (light:2*(∑ i,weight x B t i)≤total x B t-total x B s) :
    ∃ V:E,3*g≤⟪u,V⟫ ∧ ‖V‖^2≤3+4*δ ∧ ⟪point x B s,V⟫≤4*δ := by
  let A:=total x B t-total x B s
  change m≤A at floor
  change A≤δ at cap
  change 2*(∑ i,weight x B t i)≤A at light
  let w:=point x B s
  let v:=A⁻¹ • (point x B t-w)
  have ap : 0<A:=mp.trans_le floor
  obtain ⟨_,_,_,vn,vs,move⟩:=SeparableLogisticFifthPath.segment x hx u sep st ap
  change ‖v‖≤1 at vn
  change g≤⟪u,v⟫ at vs
  change A • v=point x B t-w at move
  have step : point x B t=w+A • v := by rw [move];abel
  have energy:=SeparableLogisticReferenceWork.interval x bp hx st late
  change 2*⟪w,point x B t-w⟫+‖point x B t-w‖^2≤A^2+_ at energy
  rw [←move,real_inner_smul_right,Fintype.card_fin] at energy
  have core : ⟪w,v⟫≤δ := by
    apply (mul_le_mul_iff_left₀ ap).mp
    have md:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le floor 2) dp.le
    have small:=mul_le_mul_of_nonneg_right du (sq_nonneg A)
    nlinarith only [energy,ledger,md,small,mul_le_mul_of_nonneg_right cap ap.le,sq_nonneg ‖A • v‖]
  obtain ⟨i,j,weak,xi,xj⟩:=SeparableLogisticFourthContact.scores x hx bp tp mp dp (by linarith only [du]) t size coal ft mt mt'
  let y:=x i+x j
  let b:=max 0 (-⟪x i,x j⟫)
  have bn : 0≤b:=le_max_left _ _
  have angle:=(abs_real_inner_le_norm (x i) (x j)).trans (by simpa only [one_mul] using mul_le_mul (hx i) (hx j) (norm_nonneg _) zero_le_one)
  have bu : b≤1 := max_le (by norm_num) (by linarith only [(abs_le.mp angle).1])
  have sum : ⟪point x B t,y⟫≤A*(δ+b/2) := by
    dsimp only [y];rw [inner_add_right]
    change _≤_+_+b*_ at xj
    nlinarith only [xi,xj,size,coal,mul_nonneg dp.le mp.le,mul_le_mul_of_nonneg_left light bn,mul_le_mul_of_nonneg_left floor dp.le]
  rw [step,inner_add_left,real_inner_smul_left] at sum
  have wy : 0≤⟪w,y⟫ := by dsimp only [y];rw [inner_add_right];exact add_nonneg (fs i) (fs j)
  have vp : ⟪v,y⟫≤δ+b/2 := (mul_le_mul_iff_right₀ ap).mp (by linarith only [wy,sum])
  have yn : ‖y‖≤2 := (norm_add_le _ _).trans (by linarith only [hx i,hx j])
  have dot:=abs_real_inner_le_norm v y
  have bot : -(2:ℝ)≤⟪v,y⟫ := by
    have bd:=mul_le_mul vn yn (norm_nonneg y) (by norm_num : (0:ℝ)≤1)
    linarith only [(abs_le.mp dot).1,bd]
  have row : ⟪w,y⟫≤3*δ := by
    nlinarith only [sum,mul_le_mul_of_nonneg_left du ap.le,mul_le_mul_of_nonneg_left bu ap.le,mul_le_mul_of_nonneg_left bot ap.le,cap]
  have paid : 2*⟪x i,x j⟫+b≤2*δ := by dsimp only [b];rcases le_total 0 (-⟪x i,x j⟫) with h|h <;> simp only [max_eq_right h,max_eq_left h] <;>linarith only [weak,dp]
  refine ⟨v+y,?_,?_,?_⟩
  · dsimp only [y];rw [inner_add_right,inner_add_right];linarith only [vs,sep i,sep j]
  · rw [norm_add_sq_real]
    have yy : ‖y‖^2≤2+2*⟪x i,x j⟫ := by dsimp only [y];rw [norm_add_sq_real];nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,pow_le_pow_left₀ (norm_nonneg _) (hx j) 2]
    nlinarith only [yy,paid,vp,pow_le_pow_left₀ (norm_nonneg _) vn 2]
  · change ⟪w,v+y⟫≤_;rw [inner_add_right];linarith only [core,row]

end LongTails.Proofs.SeparableLogisticThreePlaneTangent
