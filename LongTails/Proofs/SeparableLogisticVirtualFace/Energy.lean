import LongTails.Proofs.SeparableLogisticVirtualFace.Representatives

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiniteFace LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticVirtualFace
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Fintype J]

omit [Fintype I] in
lemma weightedError (x:I→E) (A:Finset I) (a:I→ℝ) (lo:∀i,0≤a i) (hi:∀i,a i≤1) :
    ‖∑ i∈A,a i • x i‖^2 ≤ (∑ i∈A,a i)*(∑ i∈A,‖x i‖^2) := by
  have cap : (∑ i∈A,(a i)^2) ≤ ∑ i∈A,a i := by
    apply Finset.sum_le_sum; intro i _; nlinarith only [mul_le_mul_of_nonneg_left (hi i) (lo i)]
  have nrm := norm_sum_le A (fun i=>a i • x i)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (lo _)] at nrm
  exact (pow_le_pow_left₀ (norm_nonneg _) nrm 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq A a (fun i=>‖x i‖)).trans
      (mul_le_mul_of_nonneg_right cap (Finset.sum_nonneg (fun _ _=>sq_nonneg _))))

lemma energy (x:I→E) (v:J→E) (rep:J→I) (a:I→ℝ)
    (lo:∀i,0≤a i) (hi:∀i,a i≤1) (sz:∀i,‖x i‖≤1) (vs:∀i,‖v i‖≤1)
    (near:∀i,‖x (rep i)-v i‖^2≤1-‖v i‖^2)
    {δ:ℝ} (dp:0≤δ) (du:δ≤1/4) (off:∀i j,i≠j→⟪v i,v j⟫≤δ) :
    ‖mix x a‖^2 ≤ 3*(1+(Fintype.card J:ℝ)*δ+
       (Fintype.card I:ℝ)-Fintype.card J+17*(∑ i,(1-‖v i‖^2)))*(∑ i,a i) := by
  classical
  let G := Finset.univ.filter fun i=>1-‖v i‖^2≤1/16
  let S := G.image rep
  let D:=∑i,a i
  let V:=∑i∈G,a (rep i) • v i
  let Z:=∑i∈G,a (rep i) • (x (rep i)-v i)
  let Y:=∑i∈Sᶜ,a i • x i
  let F:=∑i,(1-‖v i‖^2)
  have d0:0≤D:=Finset.sum_nonneg fun i _=>lo i
  have nd i : 0≤1-‖v i‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (vs i) 2]
  have f0:0≤F:=Finset.sum_nonneg fun i _=>nd i
  have inj:Set.InjOn rep (G: Set J):=by
    intro i hi j hj eq
    exact separation v x rep near du off (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 eq
  have gd : ∑i∈G,a (rep i) ≤ D := by
    have eq : (∑i∈S,a i) = ∑i∈G,a (rep i) := Finset.sum_image inj
    rw [←eq]
    apply Finset.sum_le_univ_sum_of_nonneg;exact lo
  have bad (i:J) (h:i∈Gᶜ) : 1≤16*(1-‖v i‖^2) := by
    have neg : ¬1-‖v i‖^2≤1/16 := by simpa [G] using h
    linarith only [lt_of_not_ge neg]
  have badCount : (Gᶜ.card:ℝ)≤16*F := by
    have z:=Finset.sum_le_sum bad
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum] at z
    exact z.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg nd) (by norm_num))
  have misc : (Sᶜ.card:ℝ) ≤ (Fintype.card I:ℝ)-Fintype.card J+16*F := by
    have e:S.card=G.card:=Finset.card_image_of_injOn inj
    have h: (Sᶜ.card:ℝ)+G.card=Fintype.card I:=by exact_mod_cast (by rw [←e];exact Finset.card_compl_add_card S : Sᶜ.card+G.card=Fintype.card I)
    have q: (Gᶜ.card:ℝ)+G.card=Fintype.card J:=by exact_mod_cast Finset.card_compl_add_card G
    linarith only [badCount,h,q]
  have vv : ‖V‖^2 ≤ (1+(Fintype.card J:ℝ)*δ)*D := by
    have h:=core v G (a ∘ rep) vs (fun _=>lo _) (fun _=>hi _) dp (fun i _ j _=>off i j)
    have gcard:(G.card:ℝ)≤Fintype.card J:=by exact_mod_cast Finset.card_le_univ G
    exact h.trans (mul_le_mul (by linarith only [mul_le_mul_of_nonneg_right gcard dp]) gd
      (Finset.sum_nonneg (fun i _=>lo _)) (by positivity))
  have zz : ‖Z‖^2 ≤ D*F := by
    have h:=weightedError (fun i=>x (rep i)-v i) G (a ∘ rep) (fun _=>lo _) (fun _=>hi _)
    have w := Finset.sum_le_sum (s:=G) fun i _=>near i
    exact h.trans (mul_le_mul gd (w.trans (Finset.sum_le_univ_sum_of_nonneg nd))
      (Finset.sum_nonneg fun i _=>sq_nonneg _) d0)
  have yy : ‖Y‖^2 ≤ D*Sᶜ.card := by
    have h:=weightedError x Sᶜ a lo hi
    have w := Finset.sum_le_sum (s:=Sᶜ) fun i _=>pow_le_pow_left₀ (norm_nonneg _) (sz i) 2
    simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at w
    exact h.trans (mul_le_mul (Finset.sum_le_univ_sum_of_nonneg lo) w
      (Finset.sum_nonneg fun i _=>sq_nonneg _) d0)
  have split : mix x a = V+Z+Y := by
    rw [mix,←Finset.sum_add_sum_compl S];congr 1
    change (∑ i∈G.image rep,a i • x i) = _
    rw [Finset.sum_image inj]
    dsimp only [V,Z];rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
    rw [←smul_add];abel_nf
  rw [split]
  have up:= (norm_add_le (V+Z) Y).trans (add_le_add (norm_add_le V Z) (le_refl ‖Y‖))
  have sq:=pow_le_pow_left₀ (norm_nonneg _) up 2
  change _ ≤ 3*(1+(Fintype.card J:ℝ)*δ+(Fintype.card I:ℝ)-Fintype.card J+17*F)*D
  nlinarith only [sq,vv,zz,yy,mul_le_mul_of_nonneg_left misc d0,
    sq_nonneg (‖V‖-‖Z‖),sq_nonneg (‖V‖-‖Y‖),sq_nonneg (‖Z‖-‖Y‖)]

lemma energyAlong (x:I→E) {B L:ℝ} (bp:0<B)
    (cap:∀a:I→ℝ,(∀i,0≤a i)→(∀i,a i≤1)→‖mix x a‖^2≤L*∑i,a i)
    (T:ℕ) (warm:∀s<T,(Fintype.card I:ℝ)/B≤∑i,weight x B s i):
    ‖point x B T‖^2≤(L+2)*total x B T := by
  induction T with
  | zero => simp [point,total,coeff]
  | succ t ih =>
    have pre:=ih fun s hs=>warm s (by omega)
    have upd:=cap (weight x B t) (fun _=>Real.sigmoid_nonneg _) (fun _=>Real.sigmoid_le_one _)
    have th:=(heat x bp t).trans (warm t (by omega))
    change ‖point x B t + mix x (weight x B t)‖^2 ≤ _
    rw [norm_add_sq_real,total_succ];linarith only [pre,upd,th]

end LongTails.Proofs.SeparableLogisticVirtualFace
