import LongTails.Proofs.SeparableLogisticRingHelper
import LongTails.Proofs.SeparableLogisticRingPath
import LongTails.Proofs.SeparableLogisticSimplexFrame
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Logic.Equiv.Fin.Rotate

open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingHelper
open LongTails.Proofs.SeparableLogisticRingPath
open LongTails.Proofs.SeparableLogisticSimplexFrame (base base_inner)
open scoped RealInnerProductSpace MatrixOrder

namespace LongTails.Proofs.SeparableLogisticRingFrame

variable {n r : ℕ}

lemma quadratic {G : Fin r → Fin r → ℝ} {f σ : ℝ} (hG : Linked G f σ) (x : Fin r → ℝ) :
    (1-σ)*∑ i, x i^2 ≤ ∑ j, ∑ i, x j*x i*G j i := by
  let w := fun j i : Fin r => |G j i|-(if i = j then 1 else 0)
  have hw (j : Fin r) : ∑ i, w j i ≤ σ := by
    dsimp only [w]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j),
      ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), hG.diag, abs_one]
    linarith [off_sum_le hG j]
  have hsym (j i : Fin r) : w j i = w i j := by
    dsimp only [w]
    rw [hG.symm j i]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hterm (j i : Fin r) :
      (if i = j then x j^2 else 0)-w j i*(x j^2+x i^2)/2 ≤ x j*x i*G j i := by
    by_cases h : i = j
    · subst i; simp [w, hG.diag]; nlinarith only []
    · have hneg := off_nonpos hG h
      simp only [w, h, ite_false, sub_zero, abs_of_nonpos hneg, zero_sub]
      nlinarith only [hneg, sq_nonneg (x j+x i), sq_nonneg (x j-x i),
        mul_nonneg (neg_nonneg.mpr hneg) (sq_nonneg (x j+x i))]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm j i
  have h1 : (1-σ)*∑ i, x i^2 ≤
      ∑ j, ∑ i, ((if i = j then x j^2 else 0)-w j i*(x j^2+x i^2)/2) := by
    have ha : ∑ j, ∑ i, (if i = j then x j^2 else 0) = ∑ j, x j^2 :=
      Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
    have hb : ∑ j, ∑ i, w j i*x j^2 ≤ σ*∑ j, x j^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)
    have hc : ∑ j, ∑ i, w j i*x i^2 ≤ σ*∑ j, x j^2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      simp_rw [hsym _ i]
      exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    have hsplit (j i : Fin r) : (if i = j then x j^2 else 0)-w j i*(x j^2+x i^2)/2 =
        (if i = j then x j^2 else 0)-(w j i*x j^2+w j i*x i^2)/2 := by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [ha]
    linarith only [hb, hc]
  linarith

lemma frame (e : Fin r ↪ Fin n) (k : Fin n) (hk : ∀ j, e j≠k)
    {G : Fin r → Fin r → ℝ} {f σ g : ℝ} (hG : Linked G f σ) (hd : (r : ℝ)*g^2 ≤ 1-σ) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (v : Fin r → EuclideanSpace ℝ (Fin n)),
      ‖u‖=1 ∧ (∀ i, ⟪u,v i⟫=0) ∧ (∀ j i, ⟪v j,v i⟫=G j i-g^2) := by
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j i => G j i-g^2
  have hM : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext j i
      simp [M, Matrix.conjTranspose_apply, hG.symm i j]
    · have hq := quadratic hG x
      have hcs : (∑ i, x i)^2 ≤ (r : ℝ)*∑ i, x i^2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      have hval : star x ⬝ᵥ (M.mulVec x) = (∑ j, ∑ i, x j*x i*G j i)-g^2*(∑ i, x i)^2 := by
        have hsq : (∑ i, x i)^2 = ∑ j, ∑ i, x j*x i := by rw [sq, Finset.sum_mul_sum]
        simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, star_trivial, Finset.mul_sum]
        rw [hsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hval]
      have hx0 : 0 ≤ ∑ i, x i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith only [hq, hcs, mul_le_mul_of_nonneg_right hd hx0,
        mul_le_mul_of_nonneg_left hcs (sq_nonneg g)]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hentry (j i : Fin r) : G j i-g^2 = ∑ l, B l j*B l i := by
    have := congrFun (congrFun hB j) i
    rw [Matrix.mul_apply] at this
    simpa [M, Matrix.star_apply] using this
  refine ⟨base k, fun i => ∑ l, B l i • base (e l), by simp [base], fun i => ?_, fun j i => ?_⟩
  · simp [inner_sum, real_inner_smul_right, base_inner, fun j => Ne.symm (hk j)]
  · rw [hentry]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, base_inner,
      e.injective.eq_iff]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
    simp
    ring

noncomputable def ring (r : ℕ) (a f : ℝ) (j i : Fin r) : ℝ :=
  if i = j then 1 else
    -(f+(a-f)*((if i = finRotate r j then 1 else 0)+(if j = finRotate r i then 1 else 0)))

lemma rotate_ne (hr : 2 ≤ r) (j : Fin r) : finRotate r j ≠ j := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m+2 := ⟨r-2, by omega⟩
  rw [finRotate_apply]
  simp

lemma ring_coupled (hr : 2 ≤ r) {a f : ℝ} (hf : 0 ≤ f) (hfa : f ≤ a)
    (hcap : ((r : ℝ)-1)*f+2*(a-f) ≤ 1) :
    Coupled (ring r a f) f (((r : ℝ)-1)*f+2*(a-f)) := by
  have hd : 0 ≤ a-f := by linarith
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hadj (j i : Fin r) : (0:ℝ) ≤
      (if i = finRotate r j then 1 else 0)+(if j = finRotate r i then 1 else 0) := by
    split_ifs <;> norm_num
  have hadj2 (j i : Fin r) :
      ((if i = finRotate r j then 1 else 0)+(if j = finRotate r i then 1 else 0) : ℝ) ≤ 2 := by
    split_ifs <;> norm_num
  refine ⟨fun i => by simp [ring], fun i j => ?_, fun i j h => ?_, fun i j => ?_, fun j => ?_,
    hf, hcap⟩
  · unfold ring
    by_cases h : i = j
    · subst i; rfl
    · simp only [h, Ne.symm h, ite_false]
      ring
  · simp only [ring, h, ite_false]
    linarith [mul_nonneg hd (hadj j i)]
  · unfold ring
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false, abs_neg]
      have h1 := mul_nonneg hd (hadj j i)
      have h2 := mul_le_mul_of_nonneg_left (hadj2 j i) hd
      rw [abs_of_nonneg (by linarith)]
      nlinarith only [h1, h2, hcap, hf, hr2, mul_nonneg (show (0:ℝ) ≤ (r : ℝ)-2 by linarith) hf]
  · have hterm (i : Fin r) : ring r a f j i = (if i = j then 1+f else 0)-f-
        (a-f)*((if i = finRotate r j then 1 else 0)+(if j = finRotate r i then 1 else 0)) := by
      unfold ring
      by_cases h : i = j
      · subst i
        have h1 : j ≠ finRotate r j := (rotate_ne hr j).symm
        simp only [↓reduceIte, h1]
        ring
      · simp only [h, ite_false]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ (finRotate r j)]
    have hinv : ∑ i : Fin r, (if j = finRotate r i then (1:ℝ) else 0) = 1 := by
      have : ∀ i : Fin r, (j = finRotate r i) = (i = (finRotate r).symm j) := fun i =>
        propext ⟨fun h => by rw [h, Equiv.symm_apply_apply],
          fun h => by rw [h, Equiv.apply_symm_apply]⟩
      simp_rw [this]
      rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
    rw [hinv]
    simp
    ring

lemma linked_get {ι : Type*} (G : ι → ι → ℝ) (a : ℝ) (l : List ι)
    (h : ∀ (k : ℕ) (hk : k+1 < l.length), G l[k+1] l[k] ≤ -a) : linked G a l := by
  induction l with
  | nil => trivial
  | cons i t ih =>
    cases t with
    | nil => trivial
    | cons j t =>
      refine ⟨h 0 (by simp), ih fun k hk => ?_⟩
      exact h (k+1) (by simpa using hk)

lemma ring_linked (hr : 2 ≤ r) {a f : ℝ} (hfa : f ≤ a) :
    linked (ring r a f) a (List.finRange r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m+1 := ⟨r-1, by omega⟩
  apply linked_get
  intro k hk
  simp only [List.length_finRange] at hk
  simp only [List.getElem_finRange]
  change ring (m+1) a f (⟨k+1, hk⟩ : Fin (m+1)) ⟨k, by omega⟩ ≤ -a
  have hrot : finRotate (m+1) ⟨k, by omega⟩ = (⟨k+1, hk⟩ : Fin (m+1)) :=
    finRotate_of_lt (by omega)
  have hne : (⟨k, by omega⟩ : Fin (m+1)) ≠ ⟨k+1, hk⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  unfold ring
  rw [ite_eq_right hne, hrot, ite_eq_left rfl]
  have h0 : (0:ℝ) ≤ if (⟨k, by omega⟩ : Fin (m+1)) = finRotate (m+1) ⟨k+1, hk⟩ then 1 else 0 := by
    split_ifs <;> norm_num
  nlinarith only [h0, hfa, mul_nonneg (sub_nonneg.mpr hfa) h0]

end LongTails.Proofs.SeparableLogisticRingFrame
