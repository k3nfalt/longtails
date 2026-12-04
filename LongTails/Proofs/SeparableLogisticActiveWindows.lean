import LongTails.Proofs.SeparableLogisticTouchWindows

namespace LongTails.Proofs.SeparableLogisticActiveWindows

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticCounting
open SeparableLogisticTouchWindows SeparableLogisticTouchContraction
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma contraction {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d m : ℝ} (bp : 0<B) (tp : 0<θ)
    (dn : 0≤d) (mp : 0<m) (G : Finset (Fin n)) {r : ℕ} (size : G.card≤r)
    (angle : ∀ a∈G,∀ b∈G,a≠b → -d≤⟪x a,x b⟫) (norm : ∀ a∈G,1/2≤‖x a‖^2)
    {s v t T : ℕ} (sv : s≤v) (vt : v≤t) (tT : t≤T) (feas : ∀ a,0≤⟪point x B s,x a⟫)
    (cold : ∀ a,a∉G → ∀ l,s≤l → l<t → weight x B l a≤θ)
    (full : ∀ a∈G,∃ u,v≤u ∧ u<t ∧ θ≤weight x B u a)
    (thermal : 1/(B*θ)+(n:ℝ)*T*θ≤d*m) (floor : m≤total x B t-total x B s) :
    total x B v-total x B s≤(4*(r:ℝ)+4)*d*(total x B t-total x B s) := by
  classical
  let Z:=total x B t-total x B s
  let q:=fun a=>coeff x B v a-coeff x B s a
  have charge a (mem : a∈G) : q a≤4*d*Z := by
    obtain ⟨u,vu,ut,hit⟩:=full a mem
    have bill:=toll x hx bp tp dn G angle sv vu (ut.le.trans tT) mem (norm a mem) (feas a)
      (fun b no l sl lu=>cold b no l sl (lu.trans ut)) hit
    have cap : total x B u-total x B s≤Z := sub_le_sub_right (total_mono x B ut.le) _
    dsimp only [q]
    nlinarith only [bill,thermal,mul_le_mul_of_nonneg_left cap dn,mul_le_mul_of_nonneg_left floor dn]
  have bound a (mem : a∈Gᶜ) : q a≤(T:ℝ)*θ := (coeff_interval_le x B θ s v sv a
    (fun l sl lv=>cold a (Finset.mem_compl.mp mem) l sl (lv.trans_le vt))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show v-s≤T by omega)) tp.le)
  have hot:=Finset.sum_le_sum charge
  have ghost:=Finset.sum_le_sum bound
  simp only [Finset.sum_const,nsmul_eq_mul] at hot ghost
  have sum : (∑ a∈G,q a)+(∑ a∈Gᶜ,q a)=total x B v-total x B s :=
    (Finset.sum_add_sum_compl G q).trans (Finset.sum_sub_distrib _ _)
  have card : (G.card:ℝ)≤r := by exact_mod_cast size
  have other : (Gᶜ.card:ℝ)≤n := by exact_mod_cast (show Gᶜ.card≤n by simpa using Finset.card_le_univ Gᶜ)
  have cost:=mul_le_mul_of_nonneg_right card (show 0≤4*d*Z by have h : 0≤Z:=mp.le.trans floor;positivity)
  have rem:=mul_le_mul_of_nonneg_right other (show 0≤(T:ℝ)*θ by positivity)
  change _≤(4*(r:ℝ)+4)*d*Z
  have f : m≤Z := floor
  nlinarith only [cost,rem,sum,hot,ghost,thermal,mul_le_mul_of_nonneg_left f dn,
    mul_nonneg dn (mp.le.trans f),show 0≤1/(B*θ) by positivity]

lemma count {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d m : ℝ} (bp : 0<B) (tp : 0<θ)
    (dp : 0<d) (mp : 0<m) (σ : ℕ → ℕ) (mono : StrictMono σ) (N K T : ℕ)
    (G : Finset (Fin n)) {r : ℕ} (size : G.card=r+1)
    (angle : ∀ a∈G,∀ b∈G,a≠b → -d≤⟪x a,x b⟫) (norm : ∀ a∈G,1/2≤‖x a‖^2)
    (endT : σ N≤T) (feas : ∀ j<N,∀ b,0≤⟪point x B (σ j),x b⟫)
    (inside : confined (block x B θ σ) G 0 N)
    (mass : ∀ t,σ 0≤t → t<σ N → m≤∑ b,weight x B t b)
    (thermal : 1/(B*θ)+(n:ℝ)*T*θ≤d*m)
    (grow : total x B (σ N)-total x B (σ 0)<(1/((4*((r:ℝ)+1)+4)*d))^K*m)
    (single : ∀ j,j+2≤N → ∀ a,¬(touch x B θ (σ j)⊆{a} ∧ touch x B θ (σ j+1)⊆{a})) :
    N<2*(K+1)^r := by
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
    have pos : 0<(4*((r:ℝ)+1)+4)*d := by positivity
    have cost (j : ℕ) (jp : 1≤j) (jk : j≤K) : Z j≤(4*((r:ℝ)+1)+4)*d*Z (j+1) := by
      have ve : v (j+1)≤v (K+1) := increasing (by omega)
      have st : σ a≤v j := v0 ▸ increasing (Nat.zero_le j)
      have slow : m≤Z (j+1) := base.trans (sub_le_sub_right (total_mono x B (increasing (by omega : 1≤j+1))) _)
      rw [←show ((r+1:ℕ):ℝ)=(r:ℝ)+1 by push_cast;rfl]
      apply contraction x hx bp tp dp.le mp C (r:=r+1) capC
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
    have bound j (jk : j≤K) : (1/((4*((r:ℝ)+1)+4)*d))^j*m≤Z (j+1) := by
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
  exact interval_count f N (K+1) (by omega) hone hmiss r G 0 size (by omega)
    (fun j hj=>inside j (by omega))

end LongTails.Proofs.SeparableLogisticActiveWindows
