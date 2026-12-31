import LongTails.Proofs.PowerMarginSlots

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSlots

open PowerMarginArray PowerMarginHash

variable {ι α : Type} [Fintype ι] [Fintype α] {d l : ℕ}

abbrev Index (d : ℕ) (α ι : Type) := Fin d ⊕ ((α × Bool × ι) ⊕ (α × ι × ι))
abbrev Room (d : ℕ) (α ι : Type) := Vec (Index d α ι)

noncomputable def main (d : ℕ) (α ι : Type) [Fintype α] [Fintype ι] :
    Space d →ₗᵢ[ℝ] Room d α ι :=
  inject ⟨Sum.inl,Sum.inl_injective⟩

noncomputable def side (d : ℕ) (ι : Type) [Fintype ι] (j : α) (o : Bool) :
    Vec ι →ₗᵢ[ℝ] Room d α ι :=
  inject ⟨fun i => Sum.inr (Sum.inl (j,o,i)),by intro i k he; simpa using he⟩

noncomputable def area (d : ℕ) (ι : Type) [Fintype ι] (j : α) :
    Mat ι →ₗᵢ[ℝ] Room d α ι :=
  inject ⟨fun i => Sum.inr (Sum.inr (j,i)),by intro i k he; simpa using he⟩

lemma side_main (j : α) (o : Bool) (x : Vec ι) (v : Space d) :
    ⟪side d ι j o x,main d α ι v⟫ = 0 := separate _ _ (by simp) _ _

lemma area_main (j : α) (x : Mat ι) (v : Space d) :
    ⟪area d ι j x,main d α ι v⟫ = 0 := separate _ _ (by simp) _ _

lemma area_side (d : ℕ) (j k : α) (o : Bool) (x : Mat ι) (v : Vec ι) :
    ⟪area d ι j x,side d ι k o v⟫ = 0 := separate _ _ (by intro i w he; cases he) _ _

lemma free (d : ℕ) (j k : α) (x y : Vec ι) :
    ⟪side d ι j false x,side d ι k true y⟫ = 0 := separate _ _ (by intro i w he; cases he) _ _

lemma side_diff (d : ℕ) {j k : α} (h : j ≠ k) (x y : Vec ι) :
    ⟪side d ι j true x,side d ι k true y⟫ = 0 := separate _ _ (by intro i w he; cases he; exact h rfl) _ _

lemma area_diff (d : ℕ) {j k : α} (h : j ≠ k) (x y : Mat ι) :
    ⟪area d ι j x,area d ι k y⟫ = 0 := separate _ _ (by intro i w he; cases he; exact h rfl) _ _

noncomputable def join (v : Space d) (x : α → Vec ι) (y : α → Mat ι) :=
  main d α ι v + ∑ j, (side d ι j true (x j) + area d ι j (y j))

variable (v : Space d) (x : α → Vec ι) (y : α → Mat ι) (j : α)

lemma target (u : Space d) : ⟪join v x y,main d α ι u⟫ = ⟪v,u⟫ := by
  simp [join,inner_add_left,sum_inner,side_main,area_main]

lemma strip (u : Vec ι) : ⟪join v x y,side d ι j true u⟫ = ⟪x j,u⟫ := by
  simp only [join,inner_add_left,sum_inner,area_side,add_zero,
    real_inner_comm (side d ι j true u) (main d α ι v),side_main,zero_add]
  rw [sum_eq_single j _ (by simp),LinearIsometry.inner_map_map]
  exact fun k _ hk => side_diff _ hk _ _

lemma double (u : Mat ι) : ⟪join v x y,area d ι j u⟫ = ⟪y j,u⟫ := by
  rw [real_inner_comm]
  simp only [join,inner_add_right,inner_sum,area_side,area_main,zero_add]
  rw [sum_eq_single j _ (by simp),LinearIsometry.inner_map_map,real_inner_comm]
  exact fun k _ hk => area_diff _ hk.symm _ _

lemma clean (u : Vec ι) : ⟪join v x y,side d ι j false u⟫ = 0 := by
  rw [real_inner_comm]
  simp only [join,inner_add_right,inner_sum,free,side_main,zero_add]
  exact sum_eq_zero fun _ _ => (real_inner_comm _ _).trans (area_side _ _ _ _ _ _)

end LongTails.Proofs.PowerMarginSlots
