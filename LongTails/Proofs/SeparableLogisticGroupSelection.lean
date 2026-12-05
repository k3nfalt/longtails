import LongTails.Proofs.SeparableLogisticGroupThreshold
import LongTails.Proofs.SeparableLogisticNestedGroup

namespace LongTails.Proofs.SeparableLogisticGroupSelection

open SeparableLogisticNestedFrame
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Family {n r : ℕ} (x : Fin n → E) {e κ : ℝ} (F : Frame x e κ r) (b : ℝ) where
  label : ℕ → Fin n
  G : Finset (Fin n)
  bij : G=(Finset.range (r+2)).image label
  distinct : Set.InjOn label (Finset.range (r+2))
  count : G.card=r+2
  ends : label r=F.i ∧ label (r+1)=F.j
  radius : ∀ j<r,‖F.v j-x (label j)‖≤b
  unit : ∀ i∈G,1-b≤‖x i‖^2
  initial : ∀ i∈G,⟪F.p 0,x i⟫≤b
  angle : ∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤3*b

lemma select {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ b : ℝ} (F : Frame x e κ r)
    (en : 0≤e) (kn : 0≤κ) (bn : 0≤b) (bu : b≤1/100) (vn : ∀ j<r,‖F.v j‖≤1) :
    let U:=F.p 0+∑ j∈Finset.range r,F.v j
    let D:=‖F.p 0‖^2+(r:ℝ)+2+(r+2)*e+2*κ-‖U+(x F.i+x F.j)‖^2
    6*D+2*(e+κ)≤b^2 → Nonempty (Family x F b) := by
  intro U D cap
  obtain ⟨f,G,inj,ne,away,eq,card,_,close,low,cross⟩:=SeparableLogisticNestedGroup.choose x hx F en kn bn bu vn cap
  let label:=fun j : ℕ=>if hj:j<r then f ⟨j,hj⟩ else if j=r then F.i else F.j
  have iend : label r=F.i := by simp [label]
  have jend : label (r+1)=F.j := by simp [label]
  have inside j (hj : j<r) : label j=f ⟨j,hj⟩ := dite_eq_left hj
  have full : (Finset.range r).image label=Finset.univ.image f := by
    ext i
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩;exact ⟨⟨j,hj⟩,(inside j hj).symm⟩
    · rintro ⟨j,rfl⟩;exact ⟨j,j.isLt,inside j j.isLt⟩
  have map : G=(Finset.range (r+2)).image label := by
    rw [Finset.range_add_one,Finset.range_add_one,Finset.image_insert,Finset.image_insert,full,iend,jend,eq,Finset.insert_comm]
  have one : Set.InjOn label (Finset.range (r+2)) := by
    intro a ha t ht same
    have al:=Finset.mem_range.mp ha
    have tl:=Finset.mem_range.mp ht
    by_cases ar:a<r <;> by_cases tr:t<r
    · rw [inside _ ar,inside _ tr] at same;exact congrArg Fin.val (inj same)
    · rcases (show t=r ∨ t=r+1 by omega) with rfl|rfl
      · exact ((away ⟨a,ar⟩).1 ((inside a ar).symm.trans (same.trans iend))).elim
      · exact ((away ⟨a,ar⟩).2 ((inside a ar).symm.trans (same.trans jend))).elim
    · rcases (show a=r ∨ a=r+1 by omega) with rfl|rfl
      · exact ((away ⟨t,tr⟩).1 ((inside t tr).symm.trans (same.symm.trans iend))).elim
      · exact ((away ⟨t,tr⟩).2 ((inside t tr).symm.trans (same.symm.trans jend))).elim
    · rcases (show a=r ∨ a=r+1 by omega) with h|h <;> rcases (show t=r ∨ t=r+1 by omega) with ht|ht
      all_goals rw [h,ht] at same ⊢
      all_goals first | rfl | exact (ne (iend.symm.trans (same.trans jend))).elim | exact (ne (iend.symm.trans (same.symm.trans jend))).elim
  exact ⟨⟨label,G,map,one,card,⟨iend,jend⟩,fun j hj=>by rw [inside j hj];exact close ⟨j,hj⟩,
    fun i hi=>(low i hi).1,fun i hi=>(low i hi).2,cross⟩⟩

lemma isolate {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {g c e κ S : ℝ} (F : Frame x e κ r)
    (en : 0≤e) (kn : 0≤κ) (gp : 0<g) (normalized : c*g^2=1) (u : E) (hu : ‖u‖=1)
    (sep : ∀ i,g≤⟪u,x i⟫) (vn : ∀ j<r,‖F.v j‖≤1) (vs : ∀ j<r,g≤⟪u,F.v j⟫)
    (wu : ‖F.p 0‖≤1) (ws : g≤⟪u,F.p 0⟫) (q : Fin n → ℝ) (half : ∀ i,1/2≤q i)
    (sum : ∑ i,q i=S) (vec : ∑ i,q i • x i=S • F.p 0) (init : (n:ℝ)/2≤S)
    (past : (S*‖F.p 0‖)^2≤(n:ℝ)^2/4+(n+1)*(S-n/2)) :
    let k:ℝ:=r+2
    let b:=1/(1000*k)
    2^30*k^4≤n → n*(k*e+2*κ)≤1/128 → c≤k+(n:ℝ)^2/(((n:ℝ)-k)^2-k)+1/(128*n) →
    ∃ A : Family x F b,S≤n*(1/2+b) ∧ 1-b≤‖F.p 0‖ ∧ (∑ i∈A.G,q i)≤k/2+1/8 ∧
      ∀ i,i∉A.G → 3/4*‖F.p 0‖≤⟪F.p 0,x i⟫ := by
  intro k b large heat near
  let V:=F.p 0+(∑ j∈Finset.range r,F.v j)+(x F.i+x F.j)
  have kp : 2≤k := by dsimp only [k];linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have k0 : 0<k := by linarith only [kp]
  have bp : 0<b := by dsimp only [b];positivity
  have bk : b*k=1/1000 := by dsimp only [b];field_simp
  have bu : b≤1/100 := by nlinarith only [mul_le_mul_of_nonneg_right kp bp.le,bk,bp]
  have s:=Finset.sum_le_sum (s:=Finset.range r) (f:=fun _=>g) (fun j hj=>vs j (Finset.mem_range.mp hj))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←inner_sum] at s
  have v:=real_inner_le_norm u V
  rw [hu,one_mul] at v
  have rad : (k+1)*g≤‖V‖ := by
    dsimp only [V] at v;rw [inner_add_right,inner_add_right,inner_add_right] at v
    dsimp only [k];nlinarith only [v,s,ws,sep F.i,sep F.j]
  obtain ⟨non,_⟩:=SeparableLogisticNestedContacts.prices x F (F.p 0) kn hx vn (fun i=>by simp)
  have cost:=SeparableLogisticGroupThreshold.deficit kp large gp normalized rad (norm_nonneg _) wu en kn heat near
  have nn : 0≤‖F.p 0‖^2+k+k*e+2*κ-‖V‖^2 := by dsimp only [k,V];linarith only [non]
  obtain ⟨radial,tiny⟩:=cost nn
  obtain ⟨A⟩:=select x hx F en kn bp.le bu vn (by change 6*(‖F.p 0‖^2+(r:ℝ)+2+((r:ℝ)+2)*e+2*κ-‖V‖^2)+2*(e+κ)≤b^2;dsimp only [k] at tiny;linarith only [tiny])
  obtain ⟨short,high,cap⟩:=SeparableLogisticNestedRadial.scale kp large init (norm_nonneg _) wu past radial
  obtain ⟨mass,off⟩:=SeparableLogisticNestedRadial.project x hx q half A.G (by rw [A.count];push_cast;rfl) bp.le bu
    (by linarith only [bk]) _ sum vec (by linarith only [high,bu]) cap A.initial
  exact ⟨A,short,high,mass,off⟩

end LongTails.Proofs.SeparableLogisticGroupSelection
