import LongTails.Proofs.SeparableLogisticFourContactPrice
import LongTails.Proofs.SeparableLogisticSingleHelperWindow

namespace LongTails.Proofs.SeparableLogisticFourContactInterval

open SeparableLogisticTrajectory SeparableLogisticCoverage
open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma geometry {n:ℕ} (x:Fin n → E) (hn:n=4) (u:E) {g c δ B θ e q m:ℝ}
    (hu:‖u‖=1) (gp:0<g) (cg:c*g^2=1) (near:c-9≤q) (qn:0≤q) (qu:q≤1/10^8)
    (sep:∀ i,g≤⟪u,x i⟫) (hx:∀ i,‖x i‖≤1) (far:∀ i j,-(39/50:ℝ)≤⟪x i,x j⟫)
    (bp:0<B) (tp:0<θ) (dp:0<δ) (du:δ≤1/10^8) (ep:0<e) (eu:e≤δ) (mp:0<m) (mu:m≤1/2)
    {s t T:ℕ} (s1:1≤s) (st:s≤t) (endT:t≤T) (two:2≤total x B s) (wu:g*total x B s≤⟪u,point x B s⟫)
    (size:(n:ℝ)*θ≤e*m/8) (coal:1/(B*θ)≤e*m/4) (age:(T:ℝ)*θ≤e*m) (ledger:2*(n:ℝ)*T/B≤e*m^2)
    (fs:∀ h,0≤⟪point x B s,x h⟫) (ft:∀ h,0≤⟪point x B t,x h⟫)
    (mt:m≤∑ i,weight x B t i) (mn:m≤∑ i,weight x B (t+1) i)
    (floor:m≤total x B t-total x B s) (cap:total x B t-total x B s≤δ)
    (light:2*(∑ i,weight x B t i)≤total x B t-total x B s)
    (z:Fin n) (cold:∀ h,h≠z → ⟪point x B s,x h⟫≤2*δ) (hot:1/10≤⟪point x B s,x z⟫)
    (quiet:∀ v,s≤v → v<t → weight x B v z≤θ) :
    (∀ h,h≠z → 1/2≤‖x h‖^2) ∧ ∀ h,h≠z → ∀ r,r≠z → h≠r → -(16*(q+64*e))≤⟪x h,x r⟫ := by
  let A:=total x B t-total x B s
  let w:=point x B s
  let v:=A⁻¹ • (point x B t-w)
  let a:=fun h=>(coeff x B t h-coeff x B s h)/A
  have ap:0<A:=mp.trans_le floor
  obtain ⟨an,mix,asum,vn,vs,move⟩:=SeparableLogisticFifthPath.segment x hx u sep st ap
  change A • v=point x B t-w at move
  have sum : w+A • v=point x B t := by rw [move];abel
  have enough:=mul_le_mul_of_nonneg_left floor ep.le
  have frac:=mul_le_mul_of_nonneg_left mu ep.le
  have hours : ((t-s:ℕ):ℝ)≤T := by exact_mod_cast (show t-s≤T by omega)
  have zs:=coeff_interval_le x B θ s t st z quiet
  have leak : a z≤e := (div_le_iff₀ ap).mpr (by nlinarith only [zs,mul_le_mul_of_nonneg_right hours tp.le,age,enough])
  obtain ⟨i,j,ρ,xi,yj⟩:=SeparableLogisticFourthContact.scores x hx bp tp mp ep (by linarith only [eu,du]) t size coal ft mt mn
  have age':(s:ℝ)*θ≤e := by
    have ss : (s:ℝ)≤T := by exact_mod_cast (st.trans endT)
    nlinarith only [mul_le_mul_of_nonneg_right ss tp.le,age,frac,ep]
  refine SeparableLogisticFourContactPrice.estimate x hn u hu gp cg near qn qu sep hx far bp tp dp du ep eu ap cap s s1 two wu
    (by nlinarith only [coal,frac,ep]) age' fs i j z cold hot v vn vs a an asum mix leak ρ.le ?_ ?_ ?_
  · rw [sum];nlinarith only [xi,coal,enough,mul_nonneg ep.le mp.le]
  · rw [sum]
    nlinarith only [yj,size,coal,enough,mul_nonneg ep.le mp.le,mul_le_mul_of_nonneg_left light (le_max_left 0 (-⟪x i,x j⟫))]
  · have energy:=SeparableLogisticReferenceWork.interval x bp hx st endT
    change 2*⟪w,point x B t-w⟫+‖point x B t-w‖^2≤A^2+_ at energy
    rw [←move,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ap,Fintype.card_fin] at energy
    apply (mul_le_mul_iff_right₀ ap).mp
    nlinarith only [energy,ledger,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le floor 2) ep.le]

end LongTails.Proofs.SeparableLogisticFourContactInterval
