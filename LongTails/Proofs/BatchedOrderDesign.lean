import LongTails.Proofs.BatchedOrderNet
import LongTails.Proofs.BatchedOrderStencil

open Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.BatchedOrderDesign

open BatchedOrderStencil

def Norming {d : ℕ} (V : Finset (Pt d)) (κ : ℝ) : Prop :=
  (∀ v ∈ V, ‖v‖ ≤ 1) ∧ (∀ v ∈ V, -v ∈ V) ∧ ∀ x, ∃ v ∈ V, ‖x‖ ≤ κ*⟪x,v⟫

lemma symmetric {d : ℕ} (S : Finset (Pt d)) (κ : ℝ)
    (hs : ∀ v ∈ S, ‖v‖ ≤ 1) (hn : ∀ x, ∃ v ∈ S, ‖x‖ ≤ κ*|⟪x,v⟫|) :
    ∃ V : Finset (Pt d), V.card ≤ 2*S.card ∧ Norming V κ := by
  classical
  let V := S ∪ S.image Neg.neg
  have hin v (h : v ∈ S) : v ∈ V := mem_union_left _ h
  have hneg v (h : v ∈ S) : -v ∈ V := mem_union_right _ (mem_image_of_mem _ h)
  refine ⟨V,(card_union_le _ _).trans (by linarith only [card_image_le (s := S) (f := Neg.neg)]),?_,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with h | h
    · exact hs _ h
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      simpa using hs _ hw
  · intro v hv
    rcases mem_union.mp hv with h | h
    · exact hneg v h
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      simpa using hin w hw
  · intro x
    obtain ⟨v,hv,hle⟩ := hn x
    by_cases hh : 0 ≤ ⟪x,v⟫
    · exact ⟨v, hin _ hv, by simpa [abs_of_nonneg hh] using hle⟩
    · exact ⟨-v,hneg _ hv,by simpa [inner_neg_right,abs_of_neg (lt_of_not_ge hh)] using hle⟩

lemma net_frame (d : ℕ) : ∃ V : Finset (Pt d), V.card ≤ 2*5^d ∧ Norming V 2 := by
  obtain ⟨S,hS,hs,hcover⟩ := BatchedOrderNet.finite_cover (E := Pt d)
  obtain ⟨V,hV,hn⟩ := symmetric S 2 hs (fun x => by
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ ≤ 1 := by
      by_cases hx : ‖x‖ = 0
      · simp [y,hx]
      · simp [y,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ hx]
    obtain ⟨v,hv,hd⟩ := hcover y hy
    refine ⟨v,hv,?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hxy : ⟪x,y⟫ = ‖x‖ := by
      rw [show y = ‖x‖⁻¹ • x from rfl,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,
        ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),one_mul]
    have h := (real_inner_le_norm x (y-v)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg x))
    rw [inner_sub_right,hxy] at h
    linarith [le_abs_self ⟪x,v⟫])
  exact ⟨V,hV.trans (Nat.mul_le_mul_left 2 (by simpa using hS)),hn⟩

lemma axis_frame {d : ℕ} (hd : 0 < d) :
    ∃ V : Finset (Pt d), V.card ≤ 2*d ∧ Norming V (Real.sqrt d) := by
  classical
  let S := univ.image (axis : Fin d → Pt d)
  have hs : ∀ v ∈ S, ‖v‖ ≤ 1 := by
    rintro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (axis_norm i).le
  obtain ⟨V,hV,hn⟩ := symmetric S (Real.sqrt d) hs (fun x => by
    let i0 : Fin d := ⟨0,hd⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |x i|) ⟨i0,mem_univ _⟩
    have hsq : ‖x‖^2 ≤ d*(|x i|^2) := by
      have h := sum_le_sum (s := univ) (fun j hj => pow_le_pow_left₀ (abs_nonneg _) (hi j hj) 2)
      simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using h
    refine ⟨axis i,mem_image_of_mem _ (mem_univ _),?_⟩
    change ‖x‖ ≤ Real.sqrt d * |⟪x,EuclideanSpace.basisFun (Fin d) ℝ i⟫|
    rw [EuclideanSpace.inner_basisFun_real]
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)])
  exact ⟨V,hV.trans (Nat.mul_le_mul_left 2 (by simpa [S] using card_image_le (s := univ) (f := (axis : Fin d → Pt d)))),hn⟩

end LongTails.Proofs.BatchedOrderDesign
