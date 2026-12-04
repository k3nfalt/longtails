import LongTails.Proofs.SeparableLogisticTrajectory
import Mathlib.Data.Finset.Sort

open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFeasibleTimes

lemma select (S : Finset ℕ) {T F : ℕ} (hcard : F < S.card) (hS : ∀ k ∈ S,k<T) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ σ F ≤ T ∧ ∀ j ≤ F,σ j ∈ S := by
  let σ := fun j : ℕ => if h : j<S.card then S.orderEmbOfFin rfl ⟨j,h⟩ else T+j
  have hmem (j : ℕ) (hj : j<S.card) : σ j ∈ S := by
    simpa only [σ,dite_eq_left hj] using S.orderEmbOfFin_mem rfl ⟨j,hj⟩
  refine ⟨σ,?_,(hS _ (hmem F hcard)).le,fun j hj => hmem j (hj.trans_lt hcard)⟩
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i+1<S.card
  · have h' : i < S.card := by omega
    simp only [σ,dite_eq_left h,dite_eq_left h']
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  · by_cases h' : i < S.card
    · have hlt := hS _ (hmem i h')
      change σ i < _
      simp only [σ,dite_eq_right h]
      simp only [σ,dite_eq_left h'] at hlt ⊢; omega
    · simp [σ,h,h']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

lemma selected (x : ι → E) {B : ℝ} (hB : 0 ≤ B) (T F : ℕ)
    (hT : 2*total x B T + (F : ℝ) < T) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ σ F ≤ T ∧ ∀ j ≤ F,∀ i,0 ≤ ⟪point x B (σ j),x i⟫ := by
  classical
  let good := fun t : ℕ => ∀ i,0 ≤ ⟪point x B t,x i⟫
  let S := (Finset.range T).filter good
  let N := (Finset.range T).filter (fun t => ¬good t)
  have hhalf (t : ℕ) (ht : t ∈ N) : 1/2 ≤ ∑ i,weight x B t i := by
    have hh := (Finset.mem_filter.mp ht).2
    change ¬∀ i,0 ≤ ⟪point x B t,x i⟫ at hh
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hw := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB hi.le))
    apply le_trans _ (Finset.single_le_sum (s := Finset.univ) (fun j _ => Real.sigmoid_nonneg _) (Finset.mem_univ i))
    simpa only [weight,Real.sigmoid_zero,one_div] using hw
  have hsum : ∑ t ∈ Finset.range T, (∑ i, weight x B t i)=total x B T := by
    unfold total coeff; rw [Finset.sum_comm]
  have hN : (N.card : ℝ)/2 ≤ total x B T := by
    have hh := Finset.sum_le_sum hhalf
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    have hsub : (∑ t ∈ N,∑ i,weight x B t i) ≤ ∑ t ∈ Finset.range T,∑ i,weight x B t i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ =>
        Finset.sum_nonneg (fun i _ => Real.sigmoid_nonneg (-(B*⟪point x B t,x i⟫))))
    change ∑ t ∈ N,(∑ i, weight x B t i) ≤ ∑ t ∈ Finset.range T,(∑ i,weight x B t i) at hsub
    linarith only [hh,hsub,hsum]
  have hcount : S.card+N.card=T := by
    simpa [S,N] using Finset.card_filter_add_card_filter_not (s := Finset.range T) good
  have hF : F < S.card := by
    have hk : (S.card : ℝ)+N.card=T := by exact_mod_cast hcount
    exact_mod_cast (by linarith : (F : ℝ) < S.card)
  obtain ⟨σ,hσ,hσT,hσS⟩ := select S hF (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  exact ⟨σ,hσ,hσT,fun j hj => (Finset.mem_filter.mp (hσS j hj)).2⟩

end LongTails.Proofs.SeparableLogisticFeasibleTimes
