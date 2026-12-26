import LongTails.Proofs.LogisticMissCounting

open scoped RealInnerProductSpace
open Finset
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.LogisticMissCounting
namespace LongTails.Proofs.LogisticVisits

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

structure Control (x : ι → E) (u : E) (B θ g m : ℝ) (N : ℕ) : Prop where
  norm : ∀ i, ‖x i‖ ≤ 1
  unit : ‖u‖ = 1
  sep : ∀ i, g ≤ ⟪u,x i⟫
  gp : 0 < g
  gu : g^2 ≤ 1
  bp : 0 < B
  tp : 0 < θ
  tiny : θ ≤ 1/2
  mp : 0 < m
  mass : ∀ t < N, m ≤ ∑ i, weight x B t i
  cap : 1/(B*θ) ≤ g^2*m/4
  rest : total x B N*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4

variable {x : ι → E} {u : E} {B θ g m : ℝ} {N : ℕ}

lemma Control.gap (h : Control x u B θ g m N) {i j : ℕ} (lt : i < j) (le : j ≤ N) :
    m ≤ total x B j-total x B i := by
  have a := total_mono x B (Nat.succ_le_of_lt lt)
  rw [total_succ] at a
  linarith only [a,h.mass i (lt.trans_le le)]

lemma Control.start (h : Control x u B θ g m N) (i) : θ ≤ weight x B 0 i := by
  simpa [weight,point] using h.tiny

lemma Control.along (h : Control x u B θ g m N) {a t : ℕ} (at' : a ≤ t) :
    g*(total x B t-total x B a) ≤ ⟪u,point x B t-point x B a⟫ := by
  have eq : point x B t-point x B a = ∑ i,(coeff x B t i - coeff x B a i) • x i :=
    sub_eq_iff_eq_add'.mpr (point_interval x B a t).symm
  rw [eq,inner_sum,total,total,← sum_sub_distrib,mul_sum]
  apply sum_le_sum; intro i _
  rw [real_inner_smul_right,mul_comm]
  exact mul_le_mul_of_nonneg_left (h.sep i) (sub_nonneg.mpr (coeff_mono x B i at'))

lemma Control.score (h : Control x u B θ g m N) {t : ℕ} (ht : t ≤ N)
    {a : ℕ} (lt : a < t) {D : ℝ} (md : m ≤ D)
    (active : ∀ i s, a ≤ s → s < t → θ ≤ weight x B s i →
      ∃ v < t, θ ≤ weight x B v i ∧ total x B t-total x B v ≤ D)
    {c : ℕ} (good : feasible x B c) :
    ⟪point x B t-point x B c,point x B t-point x B a⟫ ≤
      2*D*(total x B t-total x B a) := by
  let w := fun i => coeff x B t i - coeff x B a i
  let W := total x B t-total x B a
  let U := total x B N
  have wu (i) : 0 ≤ w i := sub_nonneg.mpr (coeff_mono x B i lt.le)
  have eq : point x B t-point x B a = ∑ i,w i • x i :=
    sub_eq_iff_eq_add'.mpr (point_interval x B a t).symm
  have sum : ∑ i,w i=W := sum_sub_distrib _ _
  have mw := h.gap lt ht
  have mp := h.mp
  have d := mp.trans_le md
  have up : 0 ≤ U := (norm_nonneg _).trans (norm_point_le x B h.norm N)
  have tp := h.tp
  have nθ : 0 ≤ (N:ℝ)*θ := by positivity
  have est (i) : w i * ⟪point x B t-point x B c,x i⟫ ≤
      w i*(D+g^2*m/4)+U*(N*θ) := by
    rw [inner_sub_left]
    by_cases hh : ∃ s, a ≤ s ∧ s < t ∧ θ ≤ weight x B s i
    · obtain ⟨s,as',st,si⟩ := hh
      obtain ⟨v,vt,on,age⟩ := active i s as' st si
      have mv := (abs_le.mp (margin_move x B h.norm vt.le i)).2
      have last := (margin_touched x h.bp h.tp v i on).trans h.cap
      exact le_trans (mul_le_mul_of_nonneg_left
        (by linarith only [age,last,mv,good i] : _ ≤ D+g^2*m/4) (wu i))
        (le_add_of_nonneg_right (mul_nonneg up nθ))
    · push Not at hh
      have l : w i ≤ N*θ :=
        (coeff_interval_le x B θ a t lt.le i (fun k ak kt => (hh k ak kt).le)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t-a ≤ N by omega)) tp.le)
      have hi : ⟪point x B t,x i⟫ ≤ U :=
        (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (h.norm i)).trans
          ((norm_point_le x B h.norm t).trans (total_mono x B ht)))
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (wu i) (by positivity)))
      rw [mul_comm U]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hi,good i] : _ ≤ U) (wu i))
        (mul_le_mul_of_nonneg_right l up)
  rw [eq,inner_sum]
  simp only [real_inner_smul_right]
  apply (sum_le_sum (s:=univ) (fun i _ => est i)).trans
  rw [sum_add_distrib,← sum_mul,sum,sum_const,card_univ,nsmul_eq_mul]
  have t1 : g^2*m ≤ D := (mul_le_of_le_one_left mp.le h.gu).trans md
  have t2 : g^2*m^2 ≤ D*W := by
    rw [sq m,← mul_assoc]
    exact mul_le_mul t1 mw mp.le d.le
  change _ ≤ 2*D*W
  have rest : U*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4 := h.rest
  linarith only [rest,t2,mul_le_mul_of_nonneg_right t1
    (show 0 ≤ W from mp.le.trans mw),mul_nonneg d.le (mp.le.trans mw)]

lemma Control.ages (h : Control x u B θ g m N) {t : ℕ} (tp : 0 < t) (ht : t ≤ N) :
    ∃ A : Finset ℝ, A.card ≤ Fintype.card ι ∧
      ∀ a, a<t → ∃ D ∈ A, m ≤ D ∧ D ≤ total x B t-total x B a ∧
        ∀ c, feasible x B c → ⟪point x B t-point x B c,point x B t-point x B a⟫ ≤
          2*D*(total x B t-total x B a) := by
  classical
  let times (i) := (range t).filter (fun k => θ ≤ weight x B k i)
  have ne (i) : (times i).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr tp,h.start i⟩⟩
  let last := fun i => (times i).max' (ne i)
  let age := fun i => total x B t-total x B (last i)
  have info (i) : last i < t ∧ θ ≤ weight x B (last i) i := by
    obtain ⟨e,f⟩ := mem_filter.mp (max'_mem _ (ne i))
    exact ⟨mem_range.mp e,f⟩
  have ma (i) : m ≤ age i := h.gap (info i).1 ht
  have seen (i k) (kt : k<t) (on : θ ≤ weight x B k i) :
      age i ≤ total x B t-total x B k :=
    sub_le_sub_left (total_mono x B (show k ≤ last i from le_max' _ _
      (mem_filter.mpr ⟨mem_range.mpr kt,on⟩))) _
  let A := univ.image age
  refine ⟨A,card_image_le.trans_eq card_univ,?_⟩
  intro a at'
  let W := total x B t-total x B a
  let S := A.filter (· ≤ W)
  have active : ∃ i, θ ≤ weight x B a i := by
    by_contra! none
    have low := (h.mass a (at'.trans_le ht)).trans (sum_le_sum (s:=univ) (fun i _ => (none i).le))
    rw [sum_const,card_univ,nsmul_eq_mul] at low
    have top : m ≤ total x B N := (h.gap tp ht).trans
      ((sub_le_self _ ((norm_nonneg _).trans (norm_point_le x B h.norm _))).trans (total_mono x B ht))
    have high : m ≤ (Fintype.card ι:ℝ)*N*θ := by
      rw [mul_right_comm]
      exact low.trans (le_mul_of_one_le_right (h.mp.le.trans low)
        (by exact_mod_cast (show 1 ≤ N by omega)))
    nlinarith only [mul_le_mul top high h.mp.le (h.mp.le.trans top),h.rest,
      mul_le_mul_of_nonneg_right h.gu (sq_nonneg m),sq_pos_of_pos h.mp]
  obtain ⟨i,on⟩ := active
  have sn : S.Nonempty := ⟨age i,mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ _),seen i a at' on⟩⟩
  let D := S.max' sn
  obtain ⟨da,dw⟩ := mem_filter.mp (show D ∈ S from max'_mem _ sn)
  have md : m ≤ D := by obtain ⟨j,_,e⟩ := mem_image.mp da; exact (ma j).trans_eq e
  refine ⟨D,da,md,dw,fun c gc => h.score ht at' md ?_ gc⟩
  intro j k ak kt on
  have le := (seen j k kt on).trans (sub_le_sub_left (total_mono x B ak) _)
  exact ⟨last j,(info j).1,(info j).2,le_max' S _
    (mem_filter.mpr ⟨mem_image_of_mem age (mem_univ j),le⟩)⟩

end LongTails.Proofs.LogisticVisits
