import LongTails.Proofs.SeparableLogisticCoverage
import LongTails.Proofs.SeparableLogisticTripleTour

open scoped RealInnerProductSpace
namespace LogisticThreeRow.Cover
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticMass
noncomputable section
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]
lemma peak (x:ι→E) (B:ℝ) (s:ℕ) (u:E) {g:ℝ} (gp:0<g)
    (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (pos:0<total x B s):
    ∃i,g^2*total x B s≤⟪point x B s,x i⟫:=by
  classical
  obtain ⟨i,_,maxi⟩:=Finset.exists_max_image (Finset.univ:Finset ι) (fun i=>⟪point x B s,x i⟫) Finset.univ_nonempty
  refine ⟨i,?_⟩
  have sq:=pow_le_pow_left₀ (mul_nonneg gp.le pos.le) (displacement_lower x (coeff x B s) un (coeff_nonneg x B s) sep) 2
  rw [←point_eq] at sq
  change (g*total x B s)^2≤‖point x B s‖^2 at sq
  have a:‖point x B s‖^2≤total x B s*⟪point x B s,x i⟫:=by
    rw [←real_inner_self_eq_norm_sq]
    conv_lhs => rhs;rw [point_eq]
    rw [inner_sum,total,Finset.sum_mul]
    simp only [real_inner_smul_right]
    exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (maxi j (Finset.mem_univ j)) (coeff_nonneg x B s j)
  exact (mul_le_mul_iff_left₀ pos).mp (by nlinarith only [a,sq])
lemma interval (x:ι→E) (B:ℝ) (s:ℕ) (u:E) {g:ℝ} (gp:0<g)
    (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (rad:∀i,‖x i‖≤1) (pos:0<total x B s):
    ∃i,∀t,s≤t → total x B t≤(1+g^2/2)*total x B s →
       g^2*total x B s/2≤⟪point x B t,x i⟫:=by
  obtain ⟨i,h⟩:=peak x B s u gp un sep pos
  refine ⟨i,?_⟩
  intro t st lim
  have mv:=(abs_le.mp (margin_move x B rad st i)).1
  linarith only [h,mv,lim]
lemma idle (x:ι→E) {B θ:ℝ} (bp:0<B) (tp:0<θ) (s:ℕ) (u:E) {g:ℝ} (gp:0<g)
    (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (rad:∀i,‖x i‖≤1) (pos:0<total x B s)
    (cool:1/(B*θ)<g^2*total x B s/2):
    ∃i,∀t,s≤t → total x B t≤(1+g^2/2)*total x B s → weight x B t i<θ:=by
  obtain ⟨i,h⟩:=interval x B s u gp un sep rad pos
  refine ⟨i,fun t st small=>lt_of_not_ge (fun hot=>?_ )⟩
  exact (not_le_of_gt cool) ((h t st small).trans (margin_touched x bp tp t i hot))
end
end LogisticThreeRow.Cover

namespace LogisticThreeRow.Cover
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticTripleTour
open scoped RealInnerProductSpace
noncomputable section
def price (g S:ℝ):=2*S+4/g^2*Real.log S
lemma priceMono {g S V:ℝ} (sp:0<S) (sv:S≤V):price g S≤price g V:=by
  unfold price
  have h:=mul_le_mul_of_nonneg_left (Real.log_le_log sp sv) (by positivity:0≤4/g^2)
  linarith
lemma priceGrow {g S V:ℝ} (gp:0<g) (gu:g≤1) (sp:0<S) (big:(1+g^2/2)*S≤V):
    1≤price g V-price g S:=by
  have lp:0<1+g^2/2:=by positivity
  have nu:g^2≤1:=pow_le_one₀ gp.le gu
  have log:=Real.one_sub_inv_le_log_of_pos lp
  have bd:g^2/4≤1-(1+g^2/2)⁻¹:=by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ lp];nlinarith only [mul_nonneg (sq_nonneg g) (sub_nonneg.mpr nu)]
  have lm:=Real.log_le_log (mul_pos lp sp) big
  rw [Real.log_mul lp.ne' sp.ne'] at lm
  have hs:S≤V:=by nlinarith only [big,mul_nonneg (sq_nonneg g) sp.le]
  have c':1≤4/g^2*(Real.log V-Real.log S):=by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos gp)];linarith only [lm,bd,log]
  unfold price;linarith only [c',hs]
lemma priceHeavy {g S V:ℝ} (sp:0<S) (big:1/2≤V-S):1≤price g V-price g S:=by
  have h:=mul_le_mul_of_nonneg_left (Real.log_le_log sp (by linarith only [big]:S≤V)) (by positivity:0≤4/g^2)
  unfold price;linarith only [h,big]
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]
lemma find (x:ι→E) {B θ:ℝ} (bp:0<B) (tp:0<θ) (u:E) {g:ℝ} (gp:0<g) (gu:g≤1)
    (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (rad:∀i,‖x i‖≤1) (l K:ℕ)
    (pos:0<total x B 1) (cool:1/(B*θ)<g^2*total x B 1/2)
    (cap:price g (total x B (1+K*l))-price g (total x B 1)<K):
    ∃j<K, ∃i:ι, ∀t,1+j*l≤t → t<1+(j+1)*l →
      weight x B t i<θ ∧ (∀v:ι,0≤⟪point x B t,x v⟫):=by
  let start (j:ℕ):=1+j*l
  let M (j:ℕ):=total x B (start j)
  have mono:Monotone M:=fun _ _ h=>total_mono x B (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  have mp j:0<M j:=pos.trans_le (total_mono x B (by dsimp [start];omega))
  have good:∃j<K,price g (M (j+1))-price g (M j)<1:=by
    by_contra! bad
    have h:=prefix_sum (M:=fun j=>price g (M j)) (W:=1) K (by simpa using bad)
    simp only [one_mul,M,start,Nat.zero_mul,Nat.add_zero] at h
    exact (not_lt_of_ge h) cap
  obtain ⟨j,jK,cheap⟩:=good
  have slow:M (j+1)≤(1+g^2/2)*M j:=le_of_not_gt (fun h=>(not_le_of_gt cheap) (priceGrow gp gu (mp j) h.le))
  have small:M (j+1)-M j<1/2:=lt_of_not_ge (fun h=>(not_le_of_gt cheap) (priceHeavy (mp j) h))
  have coldJ:1/(B*θ)<g^2*M j/2:=cool.trans_le (by
    have eq:M 0=total x B 1:=by simp [M,start]
    rw [←eq];gcongr;exact mono (Nat.zero_le j))
  obtain ⟨i,idleJ⟩:=idle x bp tp (start j) u gp un sep rad (mp j) coldJ
  refine ⟨j,jK,i,?_⟩
  intro t lo hi
  refine ⟨idleJ t lo ((total_mono x B hi.le).trans slow),?_⟩
  intro v;by_contra! neg
  have wh:1/2≤weight x B t v:=by
    have h:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le))
    simpa only [Real.sigmoid_zero,one_div,weight] using h
  have all:=Finset.single_le_sum (s:=Finset.univ) (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ v)
  have lo':M j≤total x B t:=total_mono x B lo
  have hi':total x B (t+1)≤M (j+1):=total_mono x B hi
  rw [total_succ] at hi'
  linarith only [hi',lo',small,all,wh]
end
end LogisticThreeRow.Cover
