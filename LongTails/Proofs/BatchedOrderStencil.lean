import LongTails.Proofs.BatchedOrderLocalization
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.BatchedOrderStencil

abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def axis {d : ℕ} (i : Fin d) : Pt d := EuclideanSpace.basisFun (Fin d) ℝ i

lemma axis_norm {d : ℕ} (i : Fin d) : ‖axis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i

lemma abs_coord {d : ℕ} (x : Pt d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  rw [← EuclideanSpace.inner_basisFun_real (Fin d) x i]
  exact (abs_real_inner_le_norm x (axis i)).trans_eq (by rw [axis_norm,mul_one])

lemma total_coord {d : ℕ} (x : Pt d) : ∑ i, |x i| ≤ d*‖x‖ := by
  simpa using sum_le_sum (s := univ) (fun i _ => abs_coord x i)

lemma cross_upper {d : ℕ} {S : Set (Pt d)} {f : Pt d → ℝ} (hf : ConvexOn ℝ S f)
    {y : Pt d} (hy : y ∈ S) (g : Pt d) {h γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ)
    (hs : ∀ i : Fin d, ∀ a ∈ ({-h,h} : Set ℝ), y + a • axis i ∈ S ∧
      f (y + a • axis i) ≤ f y + ⟪g, a • axis i⟫ + γ*h)
    (x : Pt d) (hx : d*‖x‖ ≤ h) :
    f (y+x) ≤ f y + ⟪g,x⟫ + γ * (d*‖x‖) := by
  classical
  let w := fun i => |x i|/h
  let a := fun i => if 0 ≤ x i then h else -h
  have ha i : a i ∈ ({-h,h} : Set ℝ) := by by_cases hc : 0 ≤ x i <;> simp [a,hc]
  have hw i : 0 ≤ w i := div_nonneg (abs_nonneg _) hh.le
  have hw' : ∑ i, w i = (∑ i, |x i|)/h := by simp [w,sum_div]
  have hw1 : ∑ i, w i ≤ 1 := by rw [hw',div_le_one hh]; exact (total_coord x).trans hx
  have hexp : (∑ i, w i • (a i • axis i)) = x := by
    convert (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x using 1
    apply sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    by_cases hi : 0 ≤ x i
    · simp [w,a,hi,abs_of_nonneg hi,div_mul_cancel₀ _ hh.ne']
    · simp [w,a,hi,abs_of_neg (lt_of_not_ge hi),div_mul_cancel₀ _ hh.ne']
  have hu := BatchedOrderLocalization.affine_upper hf (innerSL ℝ g).toLinearMap hy w
    (fun i => a i • axis i) hw hw1 (fun i => (hs i _ (ha i)).1) (fun i => (hs i _ (ha i)).2)
  rw [hexp,hw'] at hu
  change f (y+x) ≤ f y + ⟪g,x⟫ + γ*h*((∑ i, |x i|)/h) at hu
  rw [show γ*h*((∑ i, |x i|)/h) = γ*(∑ i, |x i|) by field_simp] at hu
  linarith [mul_le_mul_of_nonneg_left (total_coord x) hγ]

lemma cross_accuracy {d : ℕ} {S : Set (Pt d)} {f : Pt d → ℝ} (hf : ConvexOn ℝ S f)
    {y : Pt d} (hy : y ∈ S) (g : Pt d) {h γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ)
    (hs : ∀ i : Fin d, ∀ a ∈ ({-h,h} : Set ℝ), y + a • axis i ∈ S ∧
      f (y + a • axis i) ≤ f y + ⟪g, a • axis i⟫ + γ*h)
    (x : Pt d) (hx : d*‖x‖ ≤ h) (hp : y+x ∈ S) (hm : y-x ∈ S) :
    |f (y+x) - f y - ⟪g,x⟫| ≤ γ*(d*‖x‖) := by
  have hplus := cross_upper hf hy g hh hγ hs x hx
  have hminus := cross_upper hf hy g hh hγ hs (-x) (by simpa using hx)
  rw [← sub_eq_add_neg, inner_neg_right, norm_neg] at hminus
  have hl := BatchedOrderLocalization.affine_lower hf y x hp hm ⟪g,x⟫ (γ*(d*‖x‖)) (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma tangent_support {d : ℕ} {S : Set (Pt d)} {f : Pt d → ℝ} (hf : ConvexOn ℝ S f)
    {y : Pt d} (hy : y ∈ S) (g : Pt d) {h γ : ℝ} (hh : 0 < h)
    (hloc : ∀ v, ‖v‖ ≤ h → |f (y+v) - f y - ⟪g,v⟫| ≤ γ*‖v‖)
    {x : Pt d} (hx : x ∈ S) : f y + ⟪g,x-y⟫ - γ*‖x-y‖ ≤ f x := by
  let t := min 1 (h/(1+‖x-y‖))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hh (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htt : t * ‖x-y‖ ≤ h := by
    have h' := (le_div_iff₀ (by positivity : 0 < 1+‖x-y‖)).mp (min_le_right 1 (h/(1+‖x-y‖)))
    dsimp only [t] at ht ⊢
    linarith
  apply BatchedOrderLocalization.extrapolate hf hy hx ht ht1
  have hz : ‖t • (x-y)‖ ≤ h := by simpa [norm_smul,Real.norm_of_nonneg ht.le] using htt
  have hl := (abs_le.mp (hloc _ hz)).1
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at hl
  linarith

end LongTails.Proofs.BatchedOrderStencil
