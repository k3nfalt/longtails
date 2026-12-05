import LongTails.Proofs.SeparableLogisticNestedLedger
import LongTails.Proofs.SeparableLogisticNestedSelection

namespace LongTails.Proofs.SeparableLogisticNestedFrame

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame {n : ℕ} (x : Fin n → E) (e κ : ℝ) (r : ℕ) where
  p : ℕ → E
  v : ℕ → E
  h : ℕ → ℝ
  weights : ℕ → Fin n → ℝ
  i : Fin n
  j : Fin n
  feasible : ∀ t≤r,∀ i,0≤⟪p t,x i⟫
  amount : ∀ t<r,∀ i,0≤weights t i
  unit : ∀ t<r,∑ i,weights t i=1
  mixture : ∀ t<r,v t=∑ i,weights t i • x i
  ratio : ∀ t<r,2≤h t
  advance : ∀ t<r,p (t+1)=h t • p t+v t
  paid : ∀ t<r,2*⟪p t,v t⟫≤(1-‖v t‖^2)/2+e
  weak : ⟪x i,x j⟫≤κ
  last : ⟪p r,x i+x j⟫≤e+max 0 (-⟪x i,x j⟫)/2

lemma build {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (u : E) {g B θ m e κ : ℝ}
    (sep : ∀ i,g≤⟪u,x i⟫) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (en : 0≤e)
    (kp : 0<κ) (ku : κ≤1) (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    (thermal : 2/(B*θ)+(n:ℝ)*θ≤e*m) (s : ℕ → ℕ) (H : ℕ → ℝ) (r T : ℕ)
    (initial : H 0=total x B (s 0)) (start : 0<H 0) (endT : s r+1<T)
    (ledger : 2*(n:ℝ)*T/B≤e*m^2) (feas : ∀ t≤r,∀ i,0≤⟪point x B (s t),x i⟫)
    (order : ∀ t<r,s t≤s (t+1) ∧ s (t+1)≤s r)
    (delta : ∀ t<r,H (t+1)=total x B (s (t+1))-total x B (s t))
    (floor : ∀ t<r,m≤H (t+1)) (halves : ∀ t<r,2*H (t+1)≤H t)
    (mass : m≤∑ i,weight x B (s r) i) (nextM : m≤∑ i,weight x B (s r+1) i)
    (light : 2*(∑ i,weight x B (s r) i)≤H r) :
    ∃ F : Frame x e κ r,(∀ t≤r,H t • F.p t=point x B (s t)) ∧
      (∀ t<r,∀ i,F.weights t i=(coeff x B (s (t+1)) i-coeff x B (s t) i)/H (t+1)) ∧
      (∀ t<r,H (t+1) • F.v t=point x B (s (t+1))-point x B (s t)) ∧
      (∀ t<r,‖F.v t‖≤1 ∧ g≤⟪u,F.v t⟫) ∧ ‖F.p 0‖≤1 ∧ g≤⟪u,F.p 0⟫ ∧
      (∀ t<r,2*⟪point x B (s t),F.v t⟫≤H (t+1)*(1-‖F.v t‖^2+e)) ∧ (∀ t<r,H (t+1)*F.h t=H t) := by
  let P:=fun t=>(H t)⁻¹ • point x B (s t)
  let V:=fun t=>(H (t+1))⁻¹ • (point x B (s (t+1))-point x B (s t))
  let a:=fun t i=>(coeff x B (s (t+1)) i-coeff x B (s t) i)/H (t+1)
  let h:=fun t=>H t/H (t+1)
  have pos t (ht : t≤r) : 0<H t := by
    cases t with
    | zero => exact start
    | succ t => exact mp.trans_le (floor t (by omega))
  have eq t (ht : t≤r) : H t • P t=point x B (s t) := by
    dsimp only [P];rw [smul_smul,mul_inv_cancel₀ (pos t ht).ne',one_smul]
  have seg t (ht : t<r) :
      (∀ i,0≤a t i) ∧ V t=∑ i,a t i • x i ∧ (∑ i,a t i)=1 ∧ ‖V t‖≤1 ∧ g≤⟪u,V t⟫ ∧
      H (t+1) • V t=point x B (s (t+1))-point x B (s t) := by
    have cut:=delta t ht
    dsimp only [a,V]
    rw [cut]
    exact SeparableLogisticFifthPath.segment x hx u sep (order t ht).1 (cut ▸ pos (t+1) ht)
  have work t (ht : t<r) : 2*⟪P t,V t⟫≤(1-‖V t‖^2)/2+e ∧
      2*⟪point x B (s t),V t⟫≤H (t+1)*(1-‖V t‖^2+e) := by
    have ss:=seg t ht
    have bound:=SeparableLogisticFifthPath.work x hx bp mp en (order t ht).1 ((order t ht).2.trans (by omega : s r≤T)) (P t) (V t)
      (eq t ht.le) ss.2.2.2.1 ledger
    dsimp only at bound
    rw [←delta t ht] at bound
    exact bound ss.2.2.2.2.2 (floor t ht) (halves t ht)
  obtain ⟨i,j,weak,xi,xj⟩:=SeparableLogisticFourthContact.scores x hx bp tp mp kp ku (s r) size coal (feas r le_rfl) mass nextM
  let b:=max 0 (-⟪x i,x j⟫)
  have scores : ⟪P r,x i+x j⟫≤e+b/2 := by
    apply (mul_le_mul_iff_right₀ (pos r le_rfl)).mp
    have w : H r*⟪P r,x i+x j⟫=⟪point x B (s r),x i⟫+⟪point x B (s r),x j⟫ := by rw [←real_inner_smul_left,eq r le_rfl,inner_add_right]
    have bnd:=mul_le_mul_of_nonneg_right light (le_max_left 0 (-⟪x i,x j⟫))
    have hm : m≤H r := by linarith only [light,mass,mp]
    change _≤1/(B*θ)+n*θ+b*(∑ a,weight x B (s r) a) at xj
    change _≤H r*b at bnd
    rw [show 2/(B*θ)=1/(B*θ)+1/(B*θ) by ring] at thermal
    nlinarith only [xi,xj,w,bnd,thermal,mul_le_mul_of_nonneg_left hm en]
  let F : Frame x e κ r := {
    p:=P,v:=V,h:=h,weights:=a,i:=i,j:=j
    feasible:=fun t ht i=>by dsimp only [P];rw [real_inner_smul_left];exact mul_nonneg (inv_nonneg.mpr (pos t ht).le) (feas t ht i)
    amount:=fun t ht=>(seg t ht).1
    unit:=fun t ht=>(seg t ht).2.2.1
    mixture:=fun t ht=>(seg t ht).2.1
    ratio:=fun t ht=>(le_div_iff₀ (pos (t+1) ht)).mpr (halves t ht)
    advance:=fun t ht=>by
      apply (smul_right_injective E (pos (t+1) ht).ne')
      change H (t+1) • P (t+1)=H (t+1) • (h t • P t+V t)
      rw [eq (t+1) ht,smul_add,smul_smul,show H (t+1)*h t=H t by dsimp only [h];field_simp [(pos (t+1) ht).ne'],
        eq t ht.le,(seg t ht).2.2.2.2.2]
      abel
    paid:=fun t ht=>(work t ht).1
    weak:=weak.le,last:=scores }
  have base:=SeparableLogisticFourthInterval.scaled x hx u sep (coeff x B (s 0)) (coeff_nonneg x B (s 0)) start
    initial.symm _ (point_eq x B (s 0)).symm
  exact ⟨F,eq,fun _ _ _=>rfl,fun t ht=>(seg t ht).2.2.2.2.2,fun t ht=>⟨(seg t ht).2.2.2.1,(seg t ht).2.2.2.2.1⟩,
    base.2.2.1,base.2.2.2.1,(fun t ht=>(work t ht).2),fun t ht=>by change H (t+1)*(H t/H (t+1))=H t;field_simp [(pos (t+1) ht).ne']⟩

end LongTails.Proofs.SeparableLogisticNestedFrame
