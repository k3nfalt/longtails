import LongTails.Proofs.SeparableLogisticCoverage

namespace LongTails.Proofs.SeparableLogisticTouchContraction

open SeparableLogisticTrajectory SeparableLogisticCoverage
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma toll {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d : ℝ} (bp : 0<B) (tp : 0<θ) (dn : 0≤d)
    (G : Finset (Fin n)) (angle : ∀ a∈G,∀ b∈G,a≠b → -d≤⟪x a,x b⟫)
    {s v u T : ℕ} (sv : s≤v) (vu : v≤u) (uT : u≤T) {j : Fin n} (mem : j∈G) (norm : 1/2≤‖x j‖^2)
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
      · nlinarith only [mul_le_mul_of_nonneg_left (angle a inside j mem eq) (qn a),thermal]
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
    (dn : 0≤d) (mp : 0<m) (G : Finset (Fin n)) (size : G.card≤3)
    (angle : ∀ a∈G,∀ b∈G,a≠b → -d≤⟪x a,x b⟫) (norm : ∀ a∈G,1/2≤‖x a‖^2)
    {s v t T : ℕ} (sv : s≤v) (vt : v≤t) (tT : t≤T) (feas : ∀ a,0≤⟪point x B s,x a⟫)
    (cold : ∀ a,a∉G → ∀ l,s≤l → l<t → weight x B l a≤θ)
    (full : ∀ a∈G,∃ u,v≤u ∧ u<t ∧ θ≤weight x B u a)
    (thermal : 1/(B*θ)+(n:ℝ)*T*θ≤d*m) (floor : m≤total x B t-total x B s) :
    total x B v-total x B s≤16*d*(total x B t-total x B s) := by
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
  have card : (G.card:ℝ)≤3 := by exact_mod_cast size
  have other : (Gᶜ.card:ℝ)≤n := by exact_mod_cast (show Gᶜ.card≤n by simpa using Finset.card_le_univ Gᶜ)
  have cost:=mul_le_mul_of_nonneg_right card (show 0≤4*d*Z by have h : 0≤Z:=mp.le.trans floor;positivity)
  have rem:=mul_le_mul_of_nonneg_right other (show 0≤(T:ℝ)*θ by positivity)
  change _≤16*d*Z
  have f : m≤Z := floor
  nlinarith only [cost,rem,sum,hot,ghost,thermal,mul_le_mul_of_nonneg_left f dn,
    mul_nonneg dn (mp.le.trans f),show 0≤1/(B*θ) by positivity]

end LongTails.Proofs.SeparableLogisticTouchContraction
