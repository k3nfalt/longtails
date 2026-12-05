import LongTails.Proofs.SeparableLogisticThreeRow.ColdCover
import LongTails.Proofs.SeparableLogisticThreeRow.ReducedTrajectory
import LongTails.Proofs.SeparableLogisticFirstFaceEnergy

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage
namespace LogisticThreeRow.Peel
noncomputable section
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma peel (x:I→E) {B θ g m:ℝ} (u:E) (hx:∀i,‖x i‖≤1) (hu:‖u‖=1)
    (sep:∀i,g≤⟪u,x i⟫) (gp:0<g) (bp:0<B) (tp:0<θ) (mp:0<m)
    {K T l d s r:ℕ} (lp:0<l) (mass:∀t<T,m≤∑i,weight x B t i)
    (heat:1/(B*θ)≤g^2*m/4)
    (ghost:total x B T*((Fintype.card I:ℝ)*T*θ)≤g^2*m^2/4)
    (growth:total x B T<(1+g^2/2)^K*m)
    (A:Finset I) (size:A.card=r+d)
    (stop:s+(K+1)^d*l≤T)
    (feas:∀t,s≤t→t<s+(K+1)^d*l→∀i,0≤⟪point x B t,x i⟫)
    (conf:∀t,s≤t→t<s+(K+1)^d*l→touch x B θ t⊆A):
    ∃ v C,s≤v ∧ v+l≤s+(K+1)^d*l ∧ C⊆A ∧ C.card=r ∧
      ∀t,v≤t→t<v+l→touch x B θ t⊆C:=by
  induction d generalizing s A with
  | zero=>
    simp only [pow_zero,one_mul] at *
    exact ⟨s,A,le_rfl,le_rfl,Finset.Subset.rfl,size,conf⟩
  | succ d ih=>
    let w:=(K+1)^d*l
    have wp:0<w:=Nat.mul_pos (pow_pos (by omega) _) lp
    have factor:(K+1)^(d+1)*l=(K+1)*w:=by dsimp only [w];rw [pow_succ', Nat.mul_assoc]
    rw [factor] at stop feas conf ⊢
    have strict:s<s+(K+1)*w:=Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) wp)
    obtain ⟨k,hk,i,hi,miss⟩:=missing_block x u hx hu sep gp bp tp mp wp stop A
      (feas s le_rfl strict) conf (mass _ (strict.trans_le stop)) heat ghost growth
    have left:s≤s+k*w:=Nat.le_add_right _ _
    have right:s+k*w+w≤s+(K+1)*w:=by
      rw [Nat.add_assoc,←Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right w hk) _
    have inner:∀t,s+k*w≤t→t<s+k*w+w→touch x B θ t⊆A.erase i:=by
      intro t lo up j mem
      apply Finset.mem_erase.mpr
      refine ⟨?_,conf t (left.trans lo) (up.trans_le right) mem⟩
      rintro rfl
      obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le lo
      exact miss v (by omega) mem
    have size':(A.erase i).card=r+d:=by rw [Finset.card_erase_of_mem hi,size];omega
    obtain ⟨v,C,lv,rv,sub,hc,touchC⟩:=ih (A.erase i) size'
      (right.trans stop) (fun t lo up=>feas t (left.trans lo) (up.trans_le right)) inner
    exact ⟨v,C,left.trans lv,rv.trans right,sub.trans (Finset.erase_subset ..),hc,touchC⟩

end
end LogisticThreeRow.Peel

namespace LogisticThreeRow.Cover
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace
noncomputable section
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma chooseFace (C:Finset ι) (card:C.card=3):∃ a:LogisticThreeRow.Geometry.I↪ι,LogisticThreeRow.Reduction.face a=C:=by
  classical
  let e:Fin 3 ≃ C:=Fintype.equivOfCardEq (by simpa using card.symm)
  let a:=e.toEmbedding.trans (Function.Embedding.subtype (·∈C))
  refine ⟨a,?_⟩
  ext i
  constructor
  · intro h;obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp h;exact (e j).property
  · intro h;obtain ⟨j,eq⟩:=e.surjective ⟨i,h⟩
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val eq⟩
lemma bound (x:ι→E) (u:E) {B g θ m L U τ:ℝ} {d H K J k:ℕ}
    (n4:Fintype.card ι=4+d) (gp:0<g) (gu:g≤1)
    (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (rad:∀i,‖x i‖≤1)
    (bp:0<B) (tp:0<θ) (mp:0<m) (cost:264*(1/g^2)*L<(k:ℝ))
    (balance:2≤B*m) (cool:1/(B*θ)<g^2*((Fintype.card ι:ℝ)/2)/2)
    (heatPeel:1/(B*θ)≤g^2*m/4)
    (hot:price g (2*(Fintype.card ι:ℝ)/g^2)-price g ((Fintype.card ι:ℝ)/2)<H)
    (growth:2*(Fintype.card ι:ℝ)/g^2<(1+g^2/2)^K*m)
    (ghost:(Fintype.card ι:ℝ)*θ≤m/2)
    (dust:128*θ≤(g*m/2)/(1/g^2))
    (res:128*(1/g^2)*τ≤g*m/2)
    (one:1≤L) (lg:Real.log (1+2*U/(g*m/2))≤L)
    (levels:(1/g^2)*U<2^J*(g*m/2)):
    let l:=1+J*(2*k)
    let b:=(K+1)^d*l
    let T:=1+H*b
    let N:ℝ:=Fintype.card ι
    let P:=2*N/g^2
    P*(N*T*θ)≤g^2*m^2/4 →
    P+2*(N*T*θ)≤U → 1/(g*(B*θ))+2*(N*T*θ)≤τ →
    ¬(∀j<T,m≤∑i,weight x B j i):=by
  intro l b T N P geo lim heat mass
  have tot:total x B T≤P:=total_bound x u B gp un sep rad mp balance _ mass
  have init:=LongTails.Proofs.SeparableLogisticFirstFaceEnergy.initial x B
  have pos:0<total x B 1:=by rw [init];positivity
  have eq:total x B 1≤total x B T:=total_mono x B (by dsimp [T];omega)
  have cash:price g (total x B T)-price g (total x B 1)<H:=by
    rw [init];exact lt_of_le_of_lt (sub_le_sub_right (priceMono (g:=g) (pos.trans_le eq) tot) _) hot
  obtain ⟨j,jH,i,cheap⟩:=find x bp tp u gp gu un sep rad b H pos (init ▸ cool) cash
  let s:=1+j*b
  have stop:s+b≤T:=by dsimp [s,T];rw [Nat.add_assoc,←Nat.succ_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ jH) _
  have cond (t:ℕ) (lo:s≤t) (hi:t<s+b):weight x B t i<θ ∧ ∀v,0≤⟪point x B t,x v⟫:=by
    apply cheap _ lo;dsimp [s] at hi;rw [Nat.succ_mul];omega
  let A:Finset ι:=Finset.univ.erase i
  have size:A.card=3+d:=by simp [A,Finset.card_erase_of_mem,n4]
  have confined:∀t,s≤t → t<s+b → touch x B θ t⊆A:=by
    intro t lo hi v mem
    apply Finset.mem_erase.mpr;refine ⟨?_,Finset.mem_univ _⟩
    rintro rfl;exact (not_le_of_gt (cond _ lo hi).1) (Finset.mem_filter.mp mem).2
  have geo':total x B T*(N*T*θ)≤g^2*m^2/4:=(mul_le_mul_of_nonneg_right tot (by dsimp [N];positivity)).trans geo
  obtain ⟨v,C,sv,vc,_,sizeC,cf⟩:=LogisticThreeRow.Peel.peel x u rad un sep gp bp tp mp
    (r:=3) (d:=d) (K:=K) (T:=T) (l:=l) (by dsimp [l];omega) mass heatPeel geo' (tot.trans_lt growth) A size stop
    (fun t lo hi=>(cond t lo hi).2) confined
  obtain ⟨a,face⟩:=chooseFace C sizeC
  have fit:v+l≤T:=vc.trans stop
  have up:total x B T+2*(N*T*θ)≤U:=by linarith only [lim,tot]
  apply (not_le_of_gt cost)
  apply LogisticThreeRow.Reduction.leaf x a u gp un sep rad bp tp mp fit up
    (fun j hj=>(cond (v+j) (by omega) (by change v+l≤s+b at vc;change j<l at hj;omega)).2)
    _ mass ghost heat res dust gu one lg levels
  intro w wl y no
  apply le_of_not_ge (fun thick=>no ?_)
  rw [face]
  exact cf (v+w) (by omega) (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,thick⟩)
end
end LogisticThreeRow.Cover
