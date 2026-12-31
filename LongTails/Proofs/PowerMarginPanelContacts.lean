import LongTails.Proofs.PowerMarginPanelRows

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {T : Type} [Fintype T] [LinearOrder T]

noncomputable def picks (J : T → Finset (Fin k)) : Finset (T × Fin k) :=
  univ.filter fun p => p.2 ∈ J p.1

omit [LinearOrder T] in
lemma picks_card (J : T → Finset (Fin k)) :
    (picks J).card = ∑ t, (J t).card := by
  have he {α : Type} (U : Finset α) : U.card = ∑ _ ∈ U, (1:ℕ) := by simp
  rw [picks,he,sum_filter,Fintype.sum_prod_type]
  simp_rw [←sum_filter]
  simp

noncomputable def normal (x : T → Point d) (p : T × Fin k) := embed p.2 (x p.1)

noncomputable def mult (P : T → Memory k d) (x : T → Point d) (p : T × Fin k) :=
  ⌈16 / ‖rem (P p.1) (x p.1) p.2‖⌉₊

lemma mult_size {r L : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) (h₂ : 32 ≤ r*exp L) :
    1 ≤ (⌈16/r⌉₊:ℝ) ∧ (⌈16/r⌉₊:ℝ) ≤ exp L ∧
      16 ≤ (⌈16/r⌉₊:ℝ)*r ∧ (⌈16/r⌉₊:ℝ)*r ≤ 17 := by
  have h₃ := (div_le_iff₀ hr).mp (Nat.le_ceil (16/r))
  have h₄ := Nat.ceil_lt_add_one (show 0 ≤ 16/r by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₄.le hr.le
  rw [add_mul,div_mul_cancel₀ _ hr.ne'] at h₅
  refine ⟨?_,?_,h₃,by linarith⟩
  · exact le_of_mul_le_mul_right (by linarith only [h₁,h₃]) hr
  exact le_of_mul_le_mul_right (by linarith only [h₁,h₂,h₅]) hr

structure Ordered (P : T → Memory k d) (x : T → Point d) (J : T → Finset (Fin k)) : Prop where
  fresh : ∀ t i, i ∈ J t → 0 < ‖rem (P t) (x t) i‖
  prev : ∀ t u, t < u → ∀ i ∈ J t, x t ∈ P u i

variable {P : T → Memory k d} {x : T → Point d} {J : T → Finset (Fin k)}

lemma Ordered.pivots (h : Ordered P x J) :
    Pivots (picks J) (fun p => (mult P x p : ℝ) • normal x p) := by
  intro S hs hn
  obtain ⟨⟨t,i⟩,hi,ht⟩ := exists_max_image S Prod.fst hn
  have hi' : i ∈ J t := (mem_filter.mp (hs hi)).2
  have hp := h.fresh t i hi'
  refine ⟨(t,i),hi,test (P t) (x t) i,norm_test _ _ _ hp,?_,?_⟩
  · rw [real_inner_smul_right]
    unfold mult normal
    simp only [tested]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  rintro ⟨u,j⟩ hj hn
  rw [real_inner_smul_right,test,normal,embed_inner,part]
  by_cases he : i=j
  swap
  · simp [he]
  subst j
  have hut : u < t := lt_of_le_of_ne (ht (u,i) hj) (by
    intro h'
    exact hn (Prod.ext h' rfl))
  have hj' : i ∈ J u := (mem_filter.mp (hs hj)).2
  rw [ite_eq_left rfl,orth _ _ _ (h.prev u t hut i hj'),mul_zero]

end LongTails.Proofs.PowerMarginPanel
