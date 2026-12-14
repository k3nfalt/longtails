import LongTails.Proofs.LogisticNeighborChain
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open SeparableLogisticIncidence SeparableLogisticGraphFlux

variable {d : ℕ} {C : Chain d}

namespace Path

variable (P : Path C)

def conduct (C : Chain d) (i j : Site d) := C.π i * C.π j * edge i j / C.c

def v (C : Chain d) (i : Site d) : Space (Site d) :=
  row (conduct C) C.π (C.s/C.c) i

def axis (C : Chain d) : Space (Site d) :=
  calibrator C.π (C.s/C.c) (fun _ => 0) 1

lemma gram (C : Chain d) (i j : Site d) : ⟪v C i,v C j⟫ = C.A i j / C.c := by
  let A := conduct C
  let u := fun k : Site d => if k=i then 1/C.π i else 0
  have ha (k l) : 0 ≤ A k l :=
    div_nonneg (mul_nonneg (mul_nonneg (C.pos k).le (C.pos l).le)
      (edge_nonneg k l)) C.c_pos.le
  have has (k l) : A k l = A l k := by
    dsimp only [A,conduct]; rw [edge_symm k l,mul_comm (C.π k)]
  have hS : ∑ k, A j k = C.π j * (C.π j * C.a j - C.s) / C.c := by
    rw [C.balance,add_sub_cancel_left,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [A,conduct]; ring
  have hU : current A u j = (∑ k,A j k)*u j - A j i/C.π i := by
    simp only [current,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    congr 1
    dsimp only [u]; simp [mul_ite,div_eq_mul_inv]
  change ⟪physical A C.π (C.s/C.c) u,row A C.π (C.s/C.c) j⟫ = _
  rw [evaluation A C.π (div_pos C.s_pos C.c_pos).le C.pos ha has,hU,hS]
  by_cases hi : i=j
  · subst j
    simp only [u,ite_true,A,conduct,edge_self,mul_zero,zero_div,sub_zero,C.diag]
    field_simp [(C.pos i).ne',C.c_pos.ne']
    ring
  · simp only [u,ite_eq_right (Ne.symm hi),ite_eq_right hi,mul_zero,zero_sub,
      zero_add,Chain.A]
    dsimp only [A,conduct]
    rw [edge_symm j i]
    field_simp [(C.pos i).ne',(C.pos j).ne',C.c_pos.ne']

lemma row_norm (C : Chain d) (i : Site d) : ‖v C i‖ ≤ 1 := by
  have h : ‖v C i‖^2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq,gram,C.diag]
    exact (div_le_one C.c_pos).mpr (C.norm_upper i)
  nlinarith only [h]

lemma unit_row (C : Chain d) : ∃ i, ‖v C i‖ = 1 := by
  obtain ⟨i, hi⟩ := C.c_eq
  refine ⟨i, ?_⟩
  have h : ‖v C i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,gram,C.diag,hi,div_self C.c_pos.ne']
  nlinarith only [h,norm_nonneg (v C i)]

lemma axis_norm (C : Chain d) : ‖axis C‖ = 1 := by
  have h : ‖axis C‖^2 = 1 := by
    rw [axis,length_calibrator _ (div_pos C.s_pos C.c_pos) (fun i => (C.pos i).le)]
    simp
  nlinarith only [h,norm_nonneg (axis C)]

lemma orth (C : Chain d) (i : Site d) : ⟪axis C,v C i⟫ = 0 :=
  prescribed (conduct C) _ (div_pos C.s_pos C.c_pos) C.pos (fun _ => 0) 1 i

def terminal : Space (Site d) :=
  (Submodule.span ℝ (Set.range (v C))).starProjection
    (calibrator C.π (C.s/C.c) (P.f P.J) 0)

lemma terminal_norm : ‖P.terminal‖ ≤ C.h/1000 := by
  apply ((Submodule.span ℝ (Set.range (v C))).norm_starProjection_apply_le _).trans
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg C.h_pos.le (by norm_num))).mp
  rw [length_calibrator _ (div_pos C.s_pos C.c_pos) (fun i => (C.pos i).le)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (P.pos P.J le_rfl i).le (P.finish i).le 2) (C.pos i).le
  rw [← Finset.sum_mul,C.sum,one_mul] at h
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,div_div_eq_mul_div,div_le_iff₀ C.s_pos]
  exact (mul_le_mul_of_nonneg_right h C.c_pos.le).trans C.small_end

lemma terminal_score (i : Site d) : ⟪P.terminal,v C i⟫ = P.f P.J i := by
  let S := Submodule.span ℝ (Set.range (v C))
  have hi : v C i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  rw [terminal,S.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hi]
  exact prescribed _ _ (div_pos C.s_pos C.c_pos) C.pos _ _ _

lemma terminal_axis : ⟪P.terminal,axis C⟫ = 0 := by
  have h : P.terminal ∈ Submodule.span ℝ (Set.range (v C)) :=
    Submodule.starProjection_apply_mem _ _
  generalize P.terminal = x at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; rw [real_inner_comm,orth]
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
  | smul _ _ _ hx => rw [real_inner_smul_left,hx,mul_zero]

def χ (t : ℕ) : Space (Site d) :=
  P.terminal + ∑ k ∈ Finset.Ico t P.J, (C.c * P.q k) • v C (P.i k)

@[simp] lemma χ_end : P.χ P.J = P.terminal := by simp [χ]

lemma χ_step (t : ℕ) (ht : t < P.J) :
    P.χ (t+1) + (C.c * P.q t) • v C (P.i t) = P.χ t := by
  unfold χ
  rw [Finset.sum_eq_sum_Ico_succ_bot ht]
  abel

lemma χ_score (t : ℕ) (ht : t ≤ P.J) (i : Site d) : ⟪P.χ t,v C i⟫ = P.f t i := by
  induction ht using Nat.decreasingInduction with
  | self => rw [χ_end,terminal_score]
  | of_succ t ht ih =>
    rw [← P.χ_step t ht,inner_add_left,ih,real_inner_smul_left,gram,(P.step t ht).update]
    field_simp [C.c_pos.ne']
    ring

lemma χ_axis (t : ℕ) : ⟪P.χ t,axis C⟫ = 0 := by
  rw [χ,inner_add_left,terminal_axis,zero_add,sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  rw [real_inner_smul_left,real_inner_comm,orth,mul_zero]

lemma χ_terminal (t : ℕ) : 0 ≤ ⟪P.χ t,P.χ P.J⟫ := by
  rw [χ_end,χ,inner_add_left,real_inner_self_eq_norm_sq,sum_inner]
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k hk => ?_)
  rw [real_inner_smul_left,real_inner_comm,terminal_score]
  exact mul_nonneg (mul_nonneg C.c_pos.le
    ((div_pos C.b_pos (by norm_num : (0:ℝ) < 32)).le.trans
       (P.step k (Finset.mem_Ico.mp hk).2).lower)) (P.pos P.J le_rfl _).le

lemma χ_norm (t : ℕ) (ht : t ≤ P.J) : ‖P.χ t‖ ≤ C.h^2/100 := by
  have h : C.s * ‖P.χ t‖ ≤ C.s * (C.h/1000) + C.c * C.potential (P.f t) := by
    induction ht using Nat.decreasingInduction with
    | self =>
      rw [χ_end]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left P.terminal_norm C.s_pos.le)
        (mul_nonneg C.c_pos.le (Finset.sum_nonneg (fun i _ =>
          mul_nonneg (C.pos i).le (P.pos _ le_rfl i).le)))
    | of_succ t ht ih =>
      have hq : 0 ≤ P.q t := (div_nonneg C.b_pos.le (by norm_num)).trans (P.step t ht).lower
      have hl : ‖P.χ t‖ ≤ ‖P.χ (t+1)‖ + C.c * P.q t := by
        rw [← P.χ_step t ht]
        apply (norm_add_le _ _).trans
        rw [norm_smul,Real.norm_of_nonneg (mul_nonneg C.c_pos.le hq)]
        apply add_le_add le_rfl
        exact mul_le_of_le_one_right (mul_nonneg C.c_pos.le hq) (row_norm _ _)
      have hp : C.potential (P.f (t+1)) = C.potential (P.f t) - C.s * P.q t := by
        simp only [Chain.potential,(P.step t ht).update,mul_sub,← mul_assoc,
          Finset.sum_sub_distrib,← Finset.sum_mul,C.weighted]
      rw [hp] at ih
      nlinarith only [ih,mul_le_mul_of_nonneg_left hl C.s_pos.le]
  apply le_of_mul_le_mul_left _ C.s_pos
  have hc := (mul_le_mul_of_nonneg_left (P.bound t ht) C.c_pos.le).trans
    (mul_le_mul_of_nonneg_right C.c_le (by linarith only [C.d_pos] : 0 ≤ 2*C.D))
  rw [C.d_eq] at hc
  nlinarith only [h,hc,mul_le_mul_of_nonneg_right C.s_min C.h_pos.le,
    mul_le_mul_of_nonneg_right C.s_le C.h_pos.le,C.h_pos]

end Path

end LongTails.Proofs.LogisticNeighbor
