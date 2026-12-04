import LongTails.Proofs.SeparableLogisticFifthContacts
import LongTails.Proofs.SeparableLogisticFifthRepresentatives

namespace LongTails.Proofs.SeparableLogisticFifthGeometry

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame {n : ℕ} (x : Fin n → E) (e κ : ℝ) where
  W : E
  V : E
  Z : E
  h : ℝ
  k : ℝ
  i : Fin n
  j : Fin n
  a : Fin n → ℝ
  b : Fin n → ℝ
  hp : 2≤h
  kp : 2≤k
  an : ∀ s,0≤a s
  bn : ∀ s,0≤b s
  asum : ∑ s,a s=1
  bsum : ∑ s,b s=1
  av : V=∑ s,a s • x s
  bv : Z=∑ s,b s • x s
  wn : ∀ s,0≤⟪W,x s⟫
  pn : ∀ s,0≤⟪h • W+V,x s⟫
  qn : ∀ s,0≤⟪k • (h • W+V)+Z,x s⟫
  one : 2*⟪W,V⟫≤(1-‖V‖^2)/2+e
  two : 2*⟪h • W+V,Z⟫≤(1-‖Z‖^2)/2+e
  last : ⟪k • (h • W+V)+Z,x i+x j⟫≤e+max 0 (-⟪x i,x j⟫)/2
  weak : ⟪x i,x j⟫≤κ

lemma isolate {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ S : ℝ} (F : Frame x e κ)
    (en : 0≤e) (kn : 0≤κ) (large : (10:ℝ)^6≤n) (small : (n:ℝ)*(e+κ)≤1/20)
    (q : Fin n → ℝ) (half : ∀ s,1/2≤q s) (total : ∑ s,q s=S) (vec : ∑ s,q s • x s=S • F.W)
    (initial : (n:ℝ)/2≤S) (past : (S*‖F.W‖)^2≤(n:ℝ)^2/4+(n+1)*(S-n/2))
    (wu : ‖F.W‖≤1) (vu : ‖F.V‖≤1) (zu : ‖F.Z‖≤1)
    (price : (n:ℝ)*(5-‖F.W+F.V+F.Z+(x F.i+x F.j)‖^2+4*e+2*κ)≤41/5) :
    S≤51*(n:ℝ)/100 ∧ 99/100≤‖F.W‖ ∧
    ∃ k l, let G:Finset (Fin n):={F.i,F.j,k,l}
           G.card=4 ∧ ‖F.V-x k‖≤1/125 ∧ ‖F.Z-x l‖≤1/125 ∧
           (∀ a∈G,999/1000≤‖x a‖^2) ∧
           (∀ a∈G,∀ b∈G,a≠b → |⟪x a,x b⟫|≤1/60) ∧
           (∑ a∈G,q a)≤9/4 ∧ (∀ a,a∉G → 3/4*‖F.W‖≤⟪F.W,x a⟫) := by
  let d:=5-‖F.W+F.V+F.Z+(x F.i+x F.j)‖^2+4*e+2*κ
  let β:=max 0 (-⟪x F.i,x F.j⟫)
  have hard : ⟪x F.i,x F.j⟫≤κ-β := by
    dsimp only [β];rcases le_total 0 (-⟪x F.i,x F.j⟫) with h|h
    · rw [max_eq_right h];linarith only [kn]
    · rw [max_eq_left h,sub_zero];exact F.weak
  have wZ : 0≤⟪F.W,F.Z⟫ := by
    rw [F.bv,inner_sum];simp only [real_inner_smul_right];exact Finset.sum_nonneg (fun i _=>mul_nonneg (F.bn i) (F.wn i))
  have pZ : 0≤⟪F.h • F.W+F.V,F.Z⟫ := by
    rw [F.bv,inner_sum];simp only [real_inner_smul_right];exact Finset.sum_nonneg (fun i _=>mul_nonneg (F.bn i) (F.pn i))
  have wSum : 0≤⟪F.W,x F.i+x F.j⟫ := by rw [inner_add_right];exact add_nonneg (F.wn _) (F.wn _)
  have pSum : 0≤⟪F.h • F.W+F.V,x F.i+x F.j⟫ := by rw [inner_add_right];exact add_nonneg (F.pn _) (F.pn _)
  have sum:=SeparableLogisticFifthFrame.nonneg_costs F.W F.V F.Z (x F.i) (x F.j) F.hp F.kp en wZ wSum pSum F.one F.two F.last hard (le_refl d)
  have non (v : E) (uv : ‖v‖≤1) : 0≤1-‖v‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) uv 2]
  have h0:=non F.W wu
  have h1:=non F.V vu
  have h2:=non F.Z zu
  have h3:=non _ (hx F.i)
  have h4:=non _ (hx F.j)
  have h5 : 0≤β:=le_max_left _ _
  have h6:=mul_nonneg (by linarith only [F.hp] : 0≤F.h) (add_nonneg wZ wSum)
  have h7:=mul_nonneg (by linarith only [F.kp] : 0≤F.k) pSum
  have pay : 1-‖F.W‖^2≤d ∧ 1-‖F.V‖^2≤2*d ∧ 1-‖F.Z‖^2≤2*d ∧
      1-‖x F.i‖^2≤d ∧ 1-‖x F.j‖^2≤d ∧ β≤d ∧ F.h*(⟪F.W,F.Z⟫+⟪F.W,x F.i+x F.j⟫)≤d ∧ F.k*⟪F.h • F.W+F.V,x F.i+x F.j⟫≤d := by
    repeat' apply And.intro
    all_goals linarith only [sum,h0,h1,h2,h3,h4,h5,h6,h7]
  obtain ⟨w,v,z,ii,jj,angle,wprice,pprice⟩:=pay
  have dn:=h0.trans w
  have lo : -β≤⟪x F.i,x F.j⟫ := by linarith only [le_max_right 0 (-⟪x F.i,x F.j⟫)]
  obtain ⟨wv,wz,wi,wj,vz,vi,vj,zi,zj,ij⟩:=SeparableLogisticFifthContacts.read F.W F.V F.Z (x F.i) (x F.j)
    F.hp F.kp dn en kn h5 (F.wn _) (F.wn _) wZ (F.pn _) (F.pn _) pZ (F.qn _) (F.qn _) v z angle wprice pprice F.one F.two F.last lo F.weak
  change (n:ℝ)*d≤41/5 at price
  have tiny : 3*d+e+κ≤1/32000 := by
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_left bad (by linarith only [large] : 0<(n:ℝ)),large,price,small]
  have unit : d+e+κ≤1/10000 := by linarith only [tiny,dn]
  have cold : d+e+κ≤1/1000 := by linarith only [unit]
  obtain ⟨k,vk,kk,wk⟩:=SeparableLogisticFifthRepresentatives.representative x hx F.a F.an F.asum F.V F.W vu F.av F.wn
    (by linarith only [v,wv,tiny])
  obtain ⟨l,zl,ll,wl⟩:=SeparableLogisticFifthRepresentatives.representative x hx F.b F.bn F.bsum F.Z F.W zu F.bv F.wn
    (by linarith only [z,wz,tiny])
  let G:Finset (Fin n):={F.i,F.j,k,l}
  obtain ⟨card,low,norm,cross⟩:=SeparableLogisticFifthRepresentatives.quartet x hx F.W F.V F.Z zu vk zl
    (by linarith only [ii,cold,en,kn]) (by linarith only [jj,cold,en,kn]) kk ll (wi.trans cold) (wj.trans cold) wk wl
    (vz.trans unit) (vi.trans unit) (vj.trans unit) (zi.trans unit) (zj.trans unit) (ij.trans unit)
  have nr : 0≤(n:ℝ) := by positivity
  obtain ⟨short,rad,cap⟩:=SeparableLogisticFifthFreeze.radial_bound large initial (norm_nonneg _) wu past (le_refl (41/5:ℝ))
    ((mul_le_mul_of_nonneg_left w nr).trans price)
  obtain ⟨weights,frozen⟩:=SeparableLogisticFifthFreeze.project x hx q half G card F.W total vec rad
    (by linarith only [cap]) low
  exact ⟨short,rad,k,l,card,vk,zl,norm,cross,weights,frozen⟩

end LongTails.Proofs.SeparableLogisticFifthGeometry
