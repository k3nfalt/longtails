import LongTails.Algorithms.BatchedOrderGrid
import LongTails.Proofs.BatchedOrderStencil
import Mathlib.Probability.Distributions.Uniform

open Finset
open LongTails.Algorithms.BatchedOrderGrid

namespace LongTails.Proofs.BatchedOrderGrid

open BatchedOrderStencil

lemma pos_distance {d : ℕ} (c : Pt d) {h : ℝ} (hh : 0 ≤ h) (t : Fin d → ℕ) (M : ℕ)
    (ht : ∀ i, t i ≤ M) : ‖pos c h t - c‖ ≤ d*(h*M) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let x : Pt d := WithLp.toLp 2 (fun i => (t i : ℝ))
  have he : pos c h t - c = h • x := by simp [pos,x]
  rw [he,norm_smul,Real.norm_of_nonneg hh]
  have hnorm : ‖x‖ ≤ d*(M : ℝ) := by
    nth_rw 1 [←b.sum_repr x]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin d, (M : ℝ) := sum_le_sum (fun i _ => by
        rw [norm_smul, b.orthonormal.norm_eq_one,mul_one]
        change ‖(t i : ℝ)‖ ≤ M
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast ht i)
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hnorm hh).trans_eq (by ring)

def fill {d J : ℕ} (i : Fin d) (r : {j : Fin d // j ≠ i} → Fin J) (k : ℕ) (j : Fin d) : ℕ :=
  if h : j = i then k else (r ⟨j,h⟩).val + 1

lemma slice_step {d J : ℕ} (c : Pt d) (h : ℝ) (i : Fin d) (r : {j : Fin d // j ≠ i} → Fin J) (k : ℕ) :
    pos c h (fill i r (k+1)) = pos c h (fill i r k) + h • axis i := by
  ext j
  by_cases hh : j = i
  · subst j
    simp [pos, fill,axis,EuclideanSpace.basisFun_apply,mul_add]
    ring
  · simp [pos, fill,axis,EuclideanSpace.basisFun_apply,hh]

noncomputable def curvature {d : ℕ} (f : Pt d → ℝ) (h : ℝ) (y : Pt d) (i : Fin d) : ℝ :=
  f (y + h • axis i) + f (y - h • axis i) - 2*f y

lemma fiber_sum {d J : ℕ} (f : Pt d → ℝ) (c : Pt d) (h L : ℝ) (i : Fin d)
    (hline : ∀ (r : {j : Fin d // j ≠ i} → Fin J) k, k ≤ J →
      |f (pos c h (fill i r (k+1))) - f (pos c h (fill i r k))| ≤ L*h) :
    (∑ s : Grid d J, curvature f h (interior c h s) i) * J ≤
      (Fintype.card (Grid d J) : ℝ)*(2*L*h) := by
  classical
  let e := Equiv.funSplitAt i (Fin J)
  let F := fun (r : {j : Fin d // j ≠ i} → Fin J) k => f (pos c h (fill i r k))
  have hsum (r : {j : Fin d // j ≠ i} → Fin J) :
      (∑ k : Fin J, curvature f h (interior c h (e.symm (k,r))) i) ≤ 2*L*h := by
    have he (k : Fin J) : interior c h (e.symm (k,r)) = pos c h (fill i r (k.val+1)) := by
      apply congrArg (pos c h)
      funext j
      by_cases hh : j = i
      · subst j; simp [e,fill,Equiv.funSplitAt]
      · simp [e,fill,Equiv.funSplitAt,hh]
    have hc (k : Fin J) : curvature f h (interior c h (e.symm (k,r))) i =
        F r (k.val+2) + F r k.val - 2*F r (k.val+1) := by
      rw [curvature,he,← slice_step c h i r (k.val+1), slice_step c h i r k.val,add_sub_cancel_right]
      rw [←slice_step c h i r k.val]
    simp_rw [hc]
    rw [Fin.sum_univ_eq_sum_range (fun k => F r (k+2) + F r k - 2*F r (k+1))]
    exact (BatchedOrderLocalization.line_curvature (F r) J (hline r)).trans_eq (by ring)
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  have htot := sum_le_sum (s := univ) (fun r _ => hsum r)
  simp only [sum_const,card_univ,nsmul_eq_mul] at htot
  rw [← e.symm.sum_comp (fun s => curvature f h (interior c h s) i),Fintype.sum_prod_type,sum_comm]
  rw [hc,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right htot (Nat.cast_nonneg J)).trans_eq (by ring)

lemma uniform_tail {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (D : Ω → I → ℝ) (hD : ∀ ω i, 0 ≤ D ω i)
    {t η : ℝ} (ht : 0 < t) (hbound : ∑ ω, ∑ i, D ω i ≤ Fintype.card Ω * t * η) :
    (PMF.uniformOfFintype Ω).toMeasure.real {ω | ∃ i, t < D ω i} ≤ η := by
  classical
  let E := {ω | ∃ i, t < D ω i}
  let F := univ.filter (fun ω => ω ∈ E)
  have hl : (F.card : ℝ)*t ≤ ∑ ω, ∑ i, D ω i := by
    calc
      _ = ∑ _ω ∈ F, t := by simp
      _ ≤ ∑ ω ∈ F, ∑ i, D ω i := by
        apply sum_le_sum
        intro ω hω
        obtain ⟨i,hi⟩ := (mem_filter.mp hω).2
        exact hi.le.trans (single_le_sum (fun i _ => hD ω i) (mem_univ _))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => sum_nonneg (fun i _ => hD ω i))
  have he : (Fintype.card E) = F.card := by simp [F,E,Fintype.card_subtype]
  change ((PMF.uniformOfFintype Ω).toMeasure E).toReal ≤ η
  rw [PMF.toMeasure_uniformOfFintype_apply E (Set.toFinite E).measurableSet,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,he,div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card Ω)]
  apply le_of_mul_le_mul_right _ ht
  exact (hl.trans hbound).trans_eq (by ring)

lemma curvature_tail {d J : ℕ} (hJ : 0 < J) (f : Pt d → ℝ) (c : Pt d)
    {h L t η : ℝ} (ht : 0 < t)
    (hline : ∀ (i : Fin d) (r : {j : Fin d // j ≠ i} → Fin J) k, k ≤ J →
      |f (pos c h (fill i r (k+1))) - f (pos c h (fill i r k))| ≤ L*h)
    (hconv : ∀ s i, 0 ≤ curvature f h (interior (J := J) c h s) i)
    (htune : d*(2*L*h) ≤ J*t*η) :
    letI : NeZero J := ⟨hJ.ne'⟩
    (PMF.uniformOfFintype (Grid d J)).toMeasure.real
      {s | ∃ i, t < curvature f h (interior c h s) i} ≤ η := by
  let : NeZero J := ⟨hJ.ne'⟩
  apply uniform_tail _ hconv ht
  rw [sum_comm]
  have hs := sum_le_sum (s := univ) (fun i _ => fiber_sum f c h L i (hline i))
  rw [←sum_mul] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hJ : 0 < (J : ℝ))
  exact hs.trans (by nlinarith only [mul_le_mul_of_nonneg_left htune (Nat.cast_nonneg (Fintype.card (Grid d J)) : (0 : ℝ) ≤ _)])

end LongTails.Proofs.BatchedOrderGrid
