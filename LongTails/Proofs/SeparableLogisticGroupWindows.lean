import LongTails.Proofs.SeparableLogisticActiveWindows

namespace LongTails.Proofs.SeparableLogisticGroupWindows

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticCounting SeparableLogisticTouchWindows
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma toll {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d : ℝ} (bp : 0<B) (tp : 0<θ) (dn : 0≤d)
    (G : Finset (Fin n)) {j : Fin n} (angle : ∀ a∈G,a≠j → -d≤⟪x a,x j⟫)
    {s v u T : ℕ} (sv : s≤v) (vu : v≤u) (uT : u≤T) (norm : 1/2≤‖x j‖^2)
    (feas : 0≤⟪point x B s,x j⟫) (cold : ∀ a,a∉G → ∀ l,s≤l → l<u → weight x B l a≤θ)
    (hot : θ≤weight x B u j) :
    (coeff x B v j-coeff x B s j)/2 ≤ 1/(B*θ)+d*(total x B u-total x B s)+(n:ℝ)*T*θ := by
  classical
  let q:=fun a=>coeff x B u a-coeff x B s a
  have qn a : 0≤q a := sub_nonneg.mpr (coeff_mono x B a (sv.trans vu))
  have qi a (ha : a∉G) : q a≤(T:ℝ)*θ :=
    (coeff_interval_le x B θ s u (sv.trans vu) a (cold a ha)).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show u-s≤T by omega)) tp.le)
  have absdot a : -1≤⟪x a,x j⟫ := by
    have g:=(abs_le.mp (abs_real_inner_le_norm (x a) (x j))).1
    linarith only [g,mul_le_mul (hx a) (hx j) (norm_nonneg _) zero_le_one]
  have row a : (if a=j then q a/2 else 0)-d*q a-(T:ℝ)*θ≤q a*⟪x a,x j⟫ := by
    have thermal : 0≤(T:ℝ)*θ := by positivity
    by_cases eq : a=j
    · subst a
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq]
      nlinarith only [mul_le_mul_of_nonneg_left norm (qn j),mul_nonneg dn (qn j),thermal]
    · rw [ite_eq_right eq,zero_sub]
      by_cases inside : a∈G
      · nlinarith only [mul_le_mul_of_nonneg_left (angle a inside eq) (qn a),thermal]
      · nlinarith only [mul_le_mul_of_nonneg_left (absdot a) (qn a),qi a inside,mul_nonneg dn (qn a)]
  have bill:=Finset.sum_le_sum (s:=Finset.univ) fun a _=>row a
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bill
  have path:=point_interval x B s u
  change point x B s+(∑ a,q a • x a)=point x B u at path
  have score:=margin_touched x bp tp u j hot
  rw [←path,inner_add_left,sum_inner] at score
  simp only [real_inner_smul_left] at score
  have mass : (∑ a,q a)=total x B u-total x B s := Finset.sum_sub_distrib _ _
  rw [mass] at bill
  have later:=coeff_mono x B j vu
  change coeff x B v j≤coeff x B u j at later
  dsimp only [q] at bill score
  linarith only [bill,score,feas,later]


lemma contraction {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d m : ℝ} (bp : 0<B) (tp : 0<θ)
    (dp : 0≤d) (mp : 0<m) (C : Finset (Fin n)) (v : Fin n → ℝ) (vn : ∀ a,0≤v a)
    (bill : (∑ j∈C,v j)≤d) (angle : ∀ j∈C,∀ i∈C,i≠j → -v j≤⟪x i,x j⟫)
    (norm : ∀ a∈C,1/2≤‖x a‖^2) {s a t T : ℕ} (sa : s≤a) (at' : a≤t) (tT : t≤T)
    (feas : ∀ i,0≤⟪point x B s,x i⟫)
    (cold : ∀ i,i∉C → ∀ l,s≤l → l<t → weight x B l i≤θ)
    (full : ∀ i∈C,∃ u,a≤u ∧ u<t ∧ θ≤weight x B u i)
    (heat : (C.card+1:ℝ)*(1/(B*θ)+(n:ℝ)*T*θ)≤d*m)
    (floor : m≤total x B t-total x B s) :
    total x B a-total x B s≤4*d*(total x B t-total x B s) := by
  let Z:=total x B t-total x B s
  let H:=1/(B*θ)+(n:ℝ)*T*θ
  let q:=fun i=>coeff x B a i-coeff x B s i
  have tn : 0≤(T:ℝ)*θ := by positivity
  have price i (hi : i∈C) : q i≤2*H+2*v i*Z := by
    obtain ⟨u,au,ut,used⟩:=full i hi
    have cost:=toll x hx bp tp (vn i) C (angle i hi) sa au (ut.le.trans tT) (norm i hi) (feas i)
      (fun j bad l sl lu=>cold j bad l sl (lu.trans ut)) used
    have mono:=sub_le_sub_right (total_mono x B ut.le) (total x B s)
    dsimp only [q,H,Z]
    nlinarith only [cost,mul_le_mul_of_nonneg_left mono (vn i)]
  have groupMass:=Finset.sum_le_sum price
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Finset.mul_sum] at groupMass
  have tail i (hi:i∈Cᶜ) : q i≤(T:ℝ)*θ := (coeff_interval_le x B θ s a sa i
    (fun l sl la=>cold i (Finset.mem_compl.mp hi) l sl (la.trans_le at'))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show a-s≤T by omega)) tp.le)
  have rest:=Finset.sum_le_sum tail
  rw [Finset.sum_const,nsmul_eq_mul] at rest
  have count : (Cᶜ.card:ℝ)≤n := by exact_mod_cast (show Cᶜ.card≤n by simpa using Finset.card_le_univ Cᶜ)
  have eq : (∑ i∈C,q i)+(∑ i∈Cᶜ,q i)=total x B a-total x B s := (Finset.sum_add_sum_compl C q).trans (Finset.sum_sub_distrib _ _)
  change m≤Z at floor
  change _≤4*d*Z
  change ((C.card:ℝ)+1)*H≤_ at heat
  have ghost : (n:ℝ)*((T:ℝ)*θ)≤H := by dsimp only [H];nlinarith only [show 0≤1/(B*θ) by positivity]
  nlinarith only [groupMass,rest,eq,ghost,mul_le_mul_of_nonneg_right count tn,heat,
    mul_le_mul_of_nonneg_left floor dp,mul_le_mul_of_nonneg_right bill (mp.le.trans floor),show 0≤H by dsimp only [H];positivity]

lemma count {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d m : ℝ} (bp : 0<B) (tp : 0<θ)
    (dp : 0<d) (mp : 0<m) (σ : ℕ → ℕ) (mono : StrictMono σ) (N K T : ℕ)
    (G : Finset (Fin n)) {r : ℕ} (size : G.card=r+1)
    (v : Fin n → ℝ) (vn : ∀ i,0≤v i) (bill : (∑ i∈G,v i)≤d)
    (angle : ∀ j∈G,∀ i∈G,i≠j → -v j≤⟪x i,x j⟫) (norm : ∀ a∈G,1/2≤‖x a‖^2)
    (endT : σ N≤T) (feas : ∀ j<N,∀ b,0≤⟪point x B (σ j),x b⟫)
    (inside : confined (block x B θ σ) G 0 N)
    (mass : ∀ t,σ 0≤t → t<σ N → m≤∑ b,weight x B t b)
    (thermal : (G.card+1:ℝ)*(1/(B*θ)+(n:ℝ)*T*θ)≤d*m)
    (grow : total x B (σ N)-total x B (σ 0)<(1/(4*d))^K*m)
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
    let tme:=fun j=>σ (a+j*w)
    let Z:=fun j=>total x B (tme j)-total x B (σ a)
    have increasing : Monotone tme := fun i j h=>mono.monotone (by gcongr)
    have v0 : tme 0=σ a := by simp [tme]
    have vend : tme (K+1)≤σ N := mono.monotone last
    have vp : σ a<tme 1 := mono (show a<a+1*w by omega)
    have early : σ a<σ N := vp.trans_le ((increasing (by omega : 1≤K+1)).trans vend)
    have non : σ 0≤σ a := mono.monotone (Nat.zero_le a)
    have base : m≤Z 1 := by
      have inc:=total_mono x B (show σ a+1≤tme 1 by omega)
      rw [total_succ] at inc
      dsimp only [Z]
      linarith only [inc,mass _ non early]
    have cg : C⊆G := by
      intro b bc
      obtain ⟨j,jw,mem⟩:=miss 0 (by omega) b bc
      simp only [zero_mul,Nat.add_zero] at mem
      have aj : a+j<N := by have h:=Nat.le_mul_of_pos_left w (show 0<K+1 by omega);omega
      exact inside (a+j) aj (by simpa only [Nat.zero_add] using mem)
    have debt:= (Finset.sum_le_sum_of_subset_of_nonneg cg (fun i _ _=>vn i)).trans bill
    have card : (C.card:ℝ)≤G.card := by exact_mod_cast Finset.card_le_card cg
    have Tprice:= (mul_le_mul_of_nonneg_right (add_le_add_left card 1) (show 0≤1/(B*θ)+(n:ℝ)*T*θ by positivity)).trans thermal
    have pos : 0<4*d := by positivity
    have cost (j : ℕ) (jp : 1≤j) (jk : j≤K) : Z j≤4*d*Z (j+1) := by
      have ve : tme (j+1)≤tme (K+1) := increasing (by omega)
      have st : σ a≤tme j := v0 ▸ increasing (Nat.zero_le j)
      have slow : m≤Z (j+1) := base.trans (sub_le_sub_right (total_mono x B (increasing (by omega : 1≤j+1))) _)
      apply contraction x hx bp tp dp.le mp C v vn debt
        (fun i ic j jc=>angle i (cg ic) j (cg jc)) (fun i ic=>norm i (cg ic))
        st (increasing (by omega : j≤j+1)) (ve.trans (vend.trans endT))
        (feas a (by have h:=Nat.le_mul_of_pos_left w (show 0<K+1 by omega);omega)) _ _ Tprice slow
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
    have bound j (jk : j≤K) : (1/(4*d))^j*m≤Z (j+1) := by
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

end LongTails.Proofs.SeparableLogisticGroupWindows
