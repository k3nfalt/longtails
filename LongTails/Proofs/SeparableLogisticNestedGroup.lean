import LongTails.Proofs.SeparableLogisticNestedContacts

namespace LongTails.Proofs.SeparableLogisticNestedGroup

open SeparableLogisticNestedFrame
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma member {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (a : Fin n → ℝ) (an : ∀ i,0≤a i)
    (asum : ∑ i,a i=1) (v w : E) (vn : ‖v‖≤1) (mix : v=∑ i,a i • x i) (pos : ∀ i,0≤⟪w,x i⟫)
    {b : ℝ} (bn : 0≤b) (bu : b≤1) (price : 1-‖v‖^2+⟪w,v⟫≤b^2/2) :
    ∃ k,‖v-x k‖≤b ∧ 1-b≤‖x k‖^2 ∧ ⟪w,x k⟫≤b^2/2 := by
  obtain ⟨k,paid⟩:=SeparableLogisticFourthFrame.third x a an asum v w mix price
  have bound:=(real_inner_le_norm v (x k)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right vn (norm_nonneg (x k)))
  have square:=mul_le_mul_of_nonneg_right bu bn
  have low : 1-b^2/2≤‖x k‖ := by linarith only [bound,paid,pos k]
  have sq:=pow_le_pow_left₀ (by nlinarith only [square,bu] : 0≤1-b^2/2) low 2
  refine ⟨k,?_,?_,by linarith only [paid,bound,hx k]⟩
  · apply (sq_le_sq₀ (norm_nonneg _) bn).mp
    rw [norm_sub_sq_real];nlinarith only [paid,pos k,pow_le_pow_left₀ (norm_nonneg _) vn 2,
      pow_le_pow_left₀ (norm_nonneg _) (hx k) 2,real_inner_comm v (x k)]
  · nlinarith only [sq,square,sq_nonneg (b^2)]

lemma choose {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ b : ℝ} (F : Frame x e κ r)
    (en : 0≤e) (kn : 0≤κ) (bn : 0≤b) (bu : b≤1/100) (vn : ∀ j<r,‖F.v j‖≤1) :
    let U:=F.p 0+∑ i∈Finset.range r,F.v i
    let D:=‖F.p 0‖^2+(r:ℝ)+2+(r+2)*e+2*κ-‖U+(x F.i+x F.j)‖^2
    6*D+2*(e+κ)≤b^2 →
    ∃ (f : Fin r → Fin n) (G : Finset (Fin n)),Function.Injective f ∧
      F.i≠F.j ∧ (∀ a,f a≠F.i ∧ f a≠F.j) ∧ G=insert F.i (insert F.j (Finset.univ.image f)) ∧
      G.card=r+2 ∧ (∑ i∈G,x i)=(∑ a,x (f a))+(x F.i+x F.j) ∧
      (∀ a : Fin r,‖F.v a-x (f a)‖≤b) ∧ (∀ i∈G,1-b≤‖x i‖^2 ∧ ⟪F.p 0,x i⟫≤b) ∧
      (∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤3*b) := by
  classical
  intro U D tiny
  obtain ⟨dn,_,deficit,xi,xj,ij,vv,ve,wi,we,_,_⟩:=SeparableLogisticNestedContacts.angles x F (F.p 0) en kn hx vn (fun i=>by simp)
  change 0≤D at dn
  have b2 : b^2≤b := by nlinarith only [mul_le_mul_of_nonneg_right bu bn,bn]
  have dcap : D+e+κ≤b := by linarith only [dn,tiny,b2,en,kn,bn]
  have pick (a : Fin r) : ∃ k,‖F.v a-x k‖≤b ∧ 1-b≤‖x k‖^2 ∧ ⟪F.p 0,x k⟫≤b^2/2 := by
    apply member x hx (F.weights a) (F.amount _ a.isLt) (F.unit _ a.isLt) _ _ (vn _ a.isLt) (F.mixture _ a.isLt)
      (F.feasible 0 (Nat.zero_le _)) bn (by linarith only [bu])
    have one : 1-‖F.v a‖^2≤2*D := deficit _ a.isLt
    have two : ⟪F.p 0,F.v a⟫≤D+e := wi _ a.isLt
    linarith only [one,two,tiny,kn]
  choose f close norm small using pick
  have dir (a b' : Fin r) (ne : a≠b') : |⟪F.v a,F.v b'⟫|≤D+e := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact vv b' b'.isLt _ lt
    · rw [real_inner_comm];exact vv a a.isLt _ lt
  have internal (a b' : Fin r) (ne : a≠b') : |⟪x (f a),x (f b')⟫|≤3*b :=
    (SeparableLogisticFifthRepresentatives.disturb _ _ _ _ (hx _) (vn _ b'.isLt) (close a) (close b') (dir a b' ne)).trans
      (by linarith only [dcap,kn])
  have edge (a : Fin r) k (hk : k=F.i ∨ k=F.j) : |⟪x (f a),x k⟫|≤3*b :=
    (SeparableLogisticFifthRepresentatives.disturb _ _ _ (x k) (hx _) (hx _) (close a)
      (by simp : ‖x k-x k‖≤0) (ve k hk a a.isLt)).trans (by change D+e+b+0≤3*b;linarith only [dcap,kn,bn])
  have endnorm k (hk : k=F.i ∨ k=F.j) : 1-b≤‖x k‖^2 ∧ ⟪F.p 0,x k⟫≤b := by
    have cap : ⟪F.p 0,x k⟫≤D+e := we k hk
    have xi' : 1-‖x F.i‖^2≤D := xi
    have xj' : 1-‖x F.j‖^2≤D := xj
    rcases hk with rfl|rfl <;> constructor <;> linarith only [xi',xj',cap,dcap,en,kn]
  have pair : |⟪x F.i,x F.j⟫|≤3*b := (show |⟪x F.i,x F.j⟫|≤D+κ from ij).trans (by linarith only [dcap,en,bn])
  have dis i j (norm : 1-b≤‖x i‖^2) (ang : |⟪x i,x j⟫|≤3*b) : i≠j := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at ang
    linarith only [ang,norm,bu]
  have inj : Function.Injective f := fun a b' eq=>Classical.byContradiction fun ne=>(dis _ _ (norm a) (internal a b' ne)) eq
  have distinct:=dis _ _ (endnorm _ (Or.inl rfl)).1 pair
  have away a : f a≠F.i ∧ f a≠F.j := ⟨dis _ _ (norm a) (edge a _ (Or.inl rfl)),dis _ _ (norm a) (edge a _ (Or.inr rfl))⟩
  let G:=insert F.i (insert F.j (Finset.univ.image f))
  have notj : F.j∉Finset.univ.image f := by simpa only [Finset.mem_image,Finset.mem_univ,true_and,not_exists] using fun a=>(away a).2
  have noti : F.i∉insert F.j (Finset.univ.image f) := by
    simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,not_or,not_exists]
    exact ⟨distinct,fun a=>(away a).1⟩
  have members i (hi : i∈G) : i=F.i ∨ i=F.j ∨ ∃ a,f a=i := by
    simpa only [G,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] using hi
  refine ⟨f,G,inj,distinct,away,rfl,?_,?_,close,?_,?_⟩
  · simp only [G,Finset.card_insert_of_notMem noti,Finset.card_insert_of_notMem notj,
      Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · simp only [G,Finset.sum_insert noti,Finset.sum_insert notj,Finset.sum_image (fun _ _ _ _ h=>inj h)]
    abel
  · intro i hi
    rcases members i hi with h|h|⟨a,rfl⟩
    · exact endnorm i (Or.inl h)
    · exact endnorm i (Or.inr h)
    · exact ⟨norm _,by linarith only [small a,b2,bn]⟩
  · intro i hi j hj ne
    rcases members i hi with rfl|rfl|⟨a,rfl⟩ <;> rcases members j hj with rfl|rfl|⟨b',rfl⟩
    all_goals first | exact (ne rfl).elim | exact pair | rw [real_inner_comm];exact pair |
      exact edge _ _ (Or.inl rfl) | exact edge _ _ (Or.inr rfl) | rw [real_inner_comm];exact edge _ _ (Or.inl rfl) |
      rw [real_inner_comm];exact edge _ _ (Or.inr rfl) | exact internal _ _ (fun h=>ne (congrArg f h))

end LongTails.Proofs.SeparableLogisticNestedGroup
