import LongTails.Proofs.SeparableLogisticFifthPath

namespace LongTails.Proofs.SeparableLogisticNestedLedger

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma slack (u : E) (p v : ℕ → E) (h : ℕ → ℝ) (N : ℕ)
    (step : ∀ j<N,p (j+1)=h j • p j+v j) :
    p N-(u+∑ a∈Finset.range N,v a)=p 0-u+∑ a∈Finset.range N,(h a-1) • p a := by
  induction N with
  | zero => simp
  | succ N ih =>
    have old:=ih (fun i hi=>step i (by omega))
    rw [step N (by omega),Finset.sum_range_succ,Finset.sum_range_succ,sub_smul,one_smul]
    linear_combination (norm := abel) old

lemma work (u : E) (p v : ℕ → E) (N : ℕ) {e : ℝ}
    (paid : ∀ j<N,2*⟪p j,v j⟫≤(1-‖v j‖^2)/2+e) :
    ‖u+(∑ a∈Finset.range N,v a)‖^2+
      (∑ j∈Finset.range N,((1-‖v j‖^2)/2+2*⟪p j-(u+∑ i∈Finset.range j,v i),v j⟫))≤‖u‖^2+N*(1+e) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have pre:=ih (fun j hj=>paid j (by omega))
    have one:=paid N (by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,←add_assoc u (∑ i∈Finset.range N,v i) (v N),norm_add_sq_real (u+∑ i∈Finset.range N,v i) (v N),inner_sub_left,Nat.cast_succ]
    linarith only [pre,one]

lemma total (u : E) (p v : ℕ → E) (N : ℕ) (x y : E) {e κ β : ℝ}
    (paid : ∀ j<N,2*⟪p j,v j⟫≤(1-‖v j‖^2)/2+e)
    (last : ⟪p N,x+y⟫≤e+β/2) (weak : ⟪x,y⟫≤κ-β) :
    let U:=u+∑ i∈Finset.range N,v i
    let bill:=∑ j∈Finset.range N,((1-‖v j‖^2)/2+2*⟪p j-(u+∑ i∈Finset.range j,v i),v j⟫)
    bill+(1-‖x‖^2)+(1-‖y‖^2)+β+2*⟪p N-U,x+y⟫≤
      ‖u‖^2+N+2+(N+2)*e+2*κ-‖U+(x+y)‖^2 := by
  intro U bill
  have bound:=work u p v N paid
  change ‖U‖^2+bill≤_ at bound
  rw [norm_add_sq_real,norm_add_sq_real x y,inner_sub_left]
  linarith only [bound,last,weak]

lemma order (u : E) (p v : ℕ → E) (h : ℕ → ℝ) (j : ℕ) (z : E)
    (step : ∀ i<j,p (i+1)=h i • p i+v i) (scale : ∀ i<j,2≤h i)
    (start : 0≤⟪p 0-u,z⟫) (feas : ∀ i<j,0≤⟪p i,z⟫) :
    let U:=u+∑ a∈Finset.range j,v a
    0≤⟪p j-U,z⟫ ∧ ∀ i<j,h i*⟪p i,z⟫≤2*⟪p j-U,z⟫ := by
  intro U
  have eq : ⟪p j-U,z⟫=⟪p 0-u,z⟫+∑ i∈Finset.range j,(h i-1)*⟪p i,z⟫ := by
    dsimp only [U];rw [slack u p v h j step,inner_add_left,sum_inner];simp only [real_inner_smul_left]
  have non i (hi : i∈Finset.range j) : 0≤(h i-1)*⟪p i,z⟫ :=
    mul_nonneg (by linarith only [scale i (Finset.mem_range.mp hi)]) (feas i (Finset.mem_range.mp hi))
  rw [eq]
  refine ⟨add_nonneg start (Finset.sum_nonneg non),?_⟩
  intro i hi
  have bound:=Finset.single_le_sum non (Finset.mem_range.mpr hi)
  nlinarith only [bound,start,mul_le_mul_of_nonneg_right (scale i hi) (feas i hi)]

end LongTails.Proofs.SeparableLogisticNestedLedger
