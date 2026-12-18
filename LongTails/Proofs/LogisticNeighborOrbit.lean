import LongTails.Proofs.LogisticNeighborChain

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open SeparableLogisticIncidence SeparableLogisticGraphFlux

variable {d : ℕ} {C : Chain d}

def conduct (C : Chain d) (i j : Site d) := C.π i * C.π j * edge i j / C.c

def v (C : Chain d) (i : Site d) : Space (Site d) :=
  row (conduct C) C.π (C.s/C.c) i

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

def lift (C : Chain d) (f : Site d → ℝ) (r : ℝ) :=
  calibrator C.π (C.s/C.c) f r

lemma lift_score (C : Chain d) (f : Site d → ℝ) (r : ℝ) (i : Site d) :
    ⟪lift C f r,v C i⟫ = f i :=
  prescribed _ _ (div_pos C.s_pos C.c_pos) C.pos _ _ _

lemma lift_inner (C : Chain d) {f g : Site d → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (r t : ℝ) : r*t ≤ ⟪lift C f r,lift C g t⟫ := by
  change _ ≤ ∑ i, (lift C g t i)*(lift C f r i)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [lift,calibrator,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,Fintype.sum_unique,zero_add]
  rw [mul_comm r]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hg i)) (mul_nonneg (Real.sqrt_nonneg _) (hf i)))

end LongTails.Proofs.LogisticNeighbor
