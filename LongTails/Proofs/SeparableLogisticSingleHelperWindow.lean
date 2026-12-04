import LongTails.Proofs.SeparableLogisticFirstFaceTail
import LongTails.Proofs.SeparableLogisticThreePlaneTangent
import LongTails.Proofs.SeparableLogisticSingleHelper
import LongTails.Proofs.SeparableLogisticWindowHorizon

namespace LongTails.Proofs.SeparableLogisticSingleHelperWindow

open SeparableLogisticTrajectory SeparableLogisticCounting SeparableLogisticCoverage SeparableLogisticWindows
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma coverage {n:ℕ} [NeZero n] (x:Fin n → E) (hn:n=4) (u:E) (hu:‖u‖=1) (hx:∀ i,‖x i‖≤1)
    {B θ g m δ:ℝ} (gp:0<g) (gu:g≤1) (sep:∀ i,g≤⟪u,x i⟫) (bp:0<B) (tp:0<θ) (mp:0<m)
    {s l K T:ℕ} (s1:1≤s) (endT:s+l≤T) (len:2*(K+1)≤l) (move:total x B (s+l)-total x B s≤δ)
    (feas:∀ t<l,∀ i,0≤⟪point x B (s+t),x i⟫) (mass:∀ t<T,m≤∑ i,weight x B t i)
    (size:(n:ℝ)*θ≤g^2*m/8) (heat:1/(B*θ)≤g^2*m/4)
    (ghost:total x B T*((n:ℝ)*T*θ)≤g^2*m^2/4) (grow:total x B T<(1+g^2/2)^K*m)
    (far:2*δ<g^2*(n:ℝ)/2) (tol:1/(B*θ)≤δ) :
    ∃ z,∀ i,i≠z → ⟪point x B s,x i⟫≤2*δ := by
  obtain ⟨z,high⟩:=positive_row x u hu sep gp (by omega : 0<s) (B:=B)
  rw [Fintype.card_fin] at high
  have known (j:Fin n) (hot:2*δ<⟪point x B s,x j⟫) t (tl:t<l) : j∉touch x B θ (s+t) := by
    intro mem
    have m:=margin_touched x bp tp (s+t) j (Finset.mem_filter.mp mem).2
    have mv:=(abs_le.mp (margin_move x B hx (Nat.le_add_right s t) j)).1
    linarith only [m,mv,move,hot,tol,total_mono x B (Nat.add_le_add_left tl.le s)]
  refine ⟨z,fun j jz=>?_⟩
  by_contra! highj
  let A:=(Finset.univ.erase z).erase j
  have card : A.card=1+1 := by
    have cc:=(SeparableLogisticFirstFaceTail.separate.{0} jz.symm).2.1
    change A.card+2=n at cc
    omega
  have sub : confined (touch x B θ) A s l := by
    intro t tl i mem
    apply Finset.mem_erase.mpr
    refine ⟨fun eq=>known j highj t tl (eq ▸ mem),Finset.mem_erase.mpr ⟨fun eq=>known z (far.trans_le high) t tl (eq ▸ mem),Finset.mem_univ _⟩⟩
  have impossible:=window_limit x u hx hu sep gp gu bp tp mp endT feas mass (by simpa using size) heat (by simpa using ghost) grow card sub
  simp only [pow_one] at impossible
  omega

lemma light {n:ℕ} (x:Fin n → E) {B m U:ℝ} {s l K T:ℕ} (endT:s+l≤T) (len:K+3≤l)
    (mass:∀ t<T,m≤∑ i,weight x B t i) (cap:total x B T≤U) (growth:U<(4/3:ℝ)^K*m) :
    ∃ t,s≤t ∧ t+1<s+l ∧ m≤total x B t-total x B s ∧
      2*(∑ i,weight x B t i)≤total x B t-total x B s := by
  let P:=fun j:ℕ=>total x B (s+j)-total x B s
  have mono : Monotone P := fun _ _ h=>sub_le_sub_right (total_mono x B (Nat.add_le_add_left h s)) _
  have first : m≤P 1 := by
    dsimp only [P];rw [total_succ];linarith only [mass s (by omega)]
  have sn : 0≤total x B s := Finset.sum_nonneg fun i _=>coeff_nonneg _ _ _ _
  have bound : P (K+1)<(1+(1/3:ℝ))^K*m := by
    change total x B (s+(K+1))-total x B s<_
    rw [show 1+(1/3:ℝ)=4/3 by norm_num]
    linarith only [sn,cap,total_mono x B (by omega : s+(K+1)≤T),growth]
  obtain ⟨j,jk,quiet⟩:=small_block (by norm_num : (0:ℝ)≤1/3) mono first bound
  refine ⟨s+(j+1),by omega,by omega,first.trans (mono (by omega : 1≤j+1)),?_⟩
  dsimp only [P] at quiet
  rw [show s+(j+2)=(s+(j+1))+1 by omega,total_succ] at quiet
  linarith only [quiet]

end LongTails.Proofs.SeparableLogisticSingleHelperWindow
