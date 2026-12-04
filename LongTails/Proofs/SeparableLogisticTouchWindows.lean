import LongTails.Proofs.SeparableLogisticTouchContraction

namespace LongTails.Proofs.SeparableLogisticTouchWindows

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticCounting
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def block {n : ℕ} (x : Fin n → E) (B θ : ℝ) (σ : ℕ → ℕ) (j : ℕ) : Finset (Fin n) :=
  (Finset.Ico (σ j) (σ (j+1))).biUnion (touch x B θ)

lemma locate (σ : ℕ → ℕ) {a l t : ℕ} (lo : σ a≤t) (hi : t<σ (a+l)) :
    ∃ j<l,σ (a+j)≤t ∧ t<σ (a+j+1) := by
  induction l with
  | zero => simp at hi;omega
  | succ l ih =>
    by_cases earlier : t<σ (a+l)
    · obtain ⟨j,hj,one,two⟩:=ih earlier
      exact ⟨j,by omega,one,two⟩
    · exact ⟨l,by omega,le_of_not_gt earlier,by simpa only [Nat.add_assoc] using hi⟩

lemma cover {n : ℕ} (x : Fin n → E) {B θ : ℝ} (σ : ℕ → ℕ) (G : Finset (Fin n)) {a l : ℕ}
    (inside : confined (block x B θ σ) G a l) :
    ∀ t,σ a≤t → t<σ (a+l) → touch x B θ t⊆G := by
  intro t lo hi b hb
  obtain ⟨j,hj,one,two⟩:=locate σ lo hi
  exact inside j hj (Finset.mem_biUnion.mpr ⟨t,Finset.mem_Ico.mpr ⟨one,two⟩,hb⟩)

lemma count {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d m : ℝ} (bp : 0<B) (tp : 0<θ)
    (dp : 0<d) (mp : 0<m) (σ : ℕ → ℕ) (mono : StrictMono σ) (N K T : ℕ)
    (G : Finset (Fin n)) (size : G.card=3)
    (angle : ∀ a∈G,∀ b∈G,a≠b → -d≤⟪x a,x b⟫) (norm : ∀ a∈G,1/2≤‖x a‖^2)
    (endT : σ N≤T) (feas : ∀ j<N,∀ b,0≤⟪point x B (σ j),x b⟫)
    (inside : confined (block x B θ σ) G 0 N)
    (mass : ∀ t,σ 0≤t → t<σ N → m≤∑ b,weight x B t b)
    (thermal : 1/(B*θ)+(n:ℝ)*T*θ≤d*m)
    (grow : total x B (σ N)-total x B (σ 0)<(1/(16*d))^K*m)
    (single : ∀ j,j+2≤N → ∀ a,¬(touch x B θ (σ j)⊆{a} ∧ touch x B θ (σ j+1)⊆{a})) :
    N<2*(K+1)^2 := by
  let f:=block x B θ σ
  have hone (C : Finset (Fin n)) (a : ℕ) (hC : C.card=1) (late : a+2≤N) : ¬confined f C a 2 := by
    obtain ⟨b,rfl⟩:=Finset.card_eq_one.mp hC
    intro conf
    have middle:=cover x σ {b} conf
    have first:=mono (show a<a+1 by omega)
    have second:=mono (show a+1<a+2 by omega)
    exact single a late b ⟨middle _ le_rfl (by omega),middle _ (by omega) (by omega)⟩
  have hmiss (C : Finset (Fin n)) (a w : ℕ) (wp : 0<w) (last : a+(K+1)*w≤N)
      (conf : confined f C a ((K+1)*w)) (_ : 2≤C.card) :
      ∃ j<K+1,∃ b∈C,∀ l<w,b∉f (a+j*w+l) := by
    by_contra! miss
    let v:=fun j=>σ (a+j*w)
    let Z:=fun j=>total x B (v j)-total x B (σ a)
    have increasing : Monotone v := fun i j h=>mono.monotone (by gcongr)
    have v0 : v 0=σ a := by simp [v]
    have vend : v (K+1)≤σ N := mono.monotone last
    have vp : σ a<v 1 := mono (show a<a+1*w by omega)
    have early : σ a<σ N := vp.trans_le ((increasing (by omega : 1≤K+1)).trans vend)
    have non : σ 0≤σ a := mono.monotone (Nat.zero_le a)
    have base : m≤Z 1 := by
      have inc:=total_mono x B (show σ a+1≤v 1 by omega)
      rw [total_succ] at inc
      dsimp only [Z]
      linarith only [inc,mass _ non early]
    have cg : C⊆G := by
      intro b bc
      obtain ⟨j,jw,mem⟩:=miss 0 (by omega) b bc
      simp only [zero_mul,Nat.add_zero] at mem
      have aj : a+j<N := by have h:=Nat.le_mul_of_pos_left w (show 0<K+1 by omega);omega
      exact inside (a+j) aj (by simpa only [Nat.zero_add] using mem)
    have capC := (Finset.card_le_card cg).trans size.le
    have pos : 0<16*d := by positivity
    have cost (j : ℕ) (jp : 1≤j) (jk : j≤K) : Z j≤16*d*Z (j+1) := by
      have ve : v (j+1)≤v (K+1) := increasing (by omega)
      have st : σ a≤v j := v0 ▸ increasing (Nat.zero_le j)
      have slow : m≤Z (j+1) := base.trans (sub_le_sub_right (total_mono x B (increasing (by omega : 1≤j+1))) _)
      apply SeparableLogisticTouchContraction.contraction x hx bp tp dp.le mp C capC
        (fun i ic j jc=>angle i (cg ic) j (cg jc)) (fun i ic=>norm i (cg ic))
        st (increasing (by omega : j≤j+1)) (ve.trans (vend.trans endT))
        (feas a (by have h:=Nat.le_mul_of_pos_left w (show 0<K+1 by omega);omega)) _ _ thermal slow
      · intro b bc l sl le
        by_contra! hot
        exact bc (cover x σ C conf l sl (le.trans_le ve)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hot.le⟩))
      · intro b bc
        obtain ⟨l,lw,mem⟩:=miss j (by omega) b bc
        obtain ⟨t,interval,hot⟩:=Finset.mem_biUnion.mp mem
        obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp interval
        refine ⟨t,(mono.monotone (by omega)).trans lo,hi.trans_le (mono.monotone ?_),
          (Finset.mem_filter.mp hot).2⟩
        rw [Nat.add_mul,Nat.one_mul]
        omega
    have bound j (jk : j≤K) : (1/(16*d))^j*m≤Z (j+1) := by
      induction j with
      | zero => simpa using base
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        apply (mul_le_mul_of_nonneg_left (ih (by omega)) (one_div_pos.mpr pos).le).trans
        rw [one_div,←div_eq_inv_mul,div_le_iff₀ pos]
        simpa only [mul_comm] using cost (j+1) (by omega) (by omega)
    have final:=bound K le_rfl
    have cap:=sub_le_sub (total_mono x B vend) (total_mono x B non)
    exact grow.not_ge (final.trans cap)
  by_contra! many
  exact interval_count f N (K+1) (by omega) hone hmiss 2 G 0 size (by omega)
    (fun j hj=>inside j (by omega))

end LongTails.Proofs.SeparableLogisticTouchWindows
