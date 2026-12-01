import LongTails.Algorithms.BatchedOrderSearch
import LongTails.Proofs.BatchedOrderTangent

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSearch LongTails.Algorithms.BatchedOrderGrid

namespace LongTails.Proofs.BatchedOrderWindow

open BatchedOrderStencil BatchedOrderGrid

def Valid {p : Params} {s J : ℕ} (c : Config p s) (γ : ℝ) (f : Point p → ℝ) :
    Action p → Grid p.d J × Bool → Prop
  | .inl z,(j,_) => ∀ i, curvature f c.h (interior (base p c.ρ z) c.h j) i ≤ 2*(γ/p.d)*c.h
  | .inr (x,y),(_,b) => BatchedOrderVote.valid (f x.val) (f y.val) (γ*dist x y) b

lemma lip {p : Params} {f : Point p → ℝ}
    (hf : ∀ x y : Ball p, |f x.val - f y.val| ≤ p.L*dist x y)
    {x y : Point p} (hx : x ∈ Metric.closedBall 0 p.R) (hy : y ∈ Metric.closedBall 0 p.R) :
    |f x-f y| ≤ p.L*‖x-y‖ := by
  simpa [Subtype.dist_eq,dist_eq_norm] using hf ⟨x,hx⟩ ⟨y,hy⟩

lemma base_bounds (p : Params) (z : Ball p) {ρ : ℝ} (hR : 0 < p.R) (hρ : 0 ≤ ρ) (hρR : ρ ≤ p.R) :
    ‖base p ρ z‖ ≤ p.R-ρ ∧ ‖base p ρ z-z.val‖ ≤ ρ := by
  have hr : (0 : ℝ) < p.R := hR
  have hz : ‖z.val‖ ≤ p.R := mem_closedBall_zero_iff.mp z.property
  have hratio := (div_le_one hr).mpr hρR
  have ha : 0 ≤ ρ/(p.R : ℝ) := div_nonneg hρ hr.le
  have he := div_mul_cancel₀ ρ hr.ne'
  constructor
  · rw [base,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hratio)]
    nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hratio)]
  · rw [show base p ρ z-z.val = -(ρ/(p.R : ℝ)) • z.val by dsimp [base]; module,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hz ha).trans_eq he

lemma window {p : Params} (z : Ball p) {J : ℕ} {h ρ : ℝ} (hR : 0 < p.R) (hρ : 0 ≤ ρ)
    (hρR : ρ ≤ p.R) (hh : 0 ≤ h) (hs : p.d*(h*(J+1 : ℕ))+h ≤ ρ) :
    (∀ t : Fin p.d → ℕ, (∀ i, t i ≤ J+1) → ∀ v : Point p, ‖v‖ ≤ h →
      pos (base p ρ z) h t + v ∈ Metric.closedBall 0 p.R) ∧
    ∀ j : Grid p.d J, ‖interior (base p ρ z) h j-z.val‖ ≤ 2*ρ := by
  have hbase := base_bounds p z hR hρ hρR
  constructor
  · intro t ht v hv
    have hdist := pos_distance (base p ρ z) hh t (J+1) ht
    have hb := norm_sub_le_norm_sub_add_norm_sub (pos (base p ρ z) h t) (base p ρ z) 0
    simp only [sub_zero] at hb
    apply mem_closedBall_zero_iff.mpr
    exact (norm_add_le _ _).trans (by linarith [hbase.1])
  · intro j
    have hd := pos_distance (base p ρ z) hh (fun i => (j i).val+1) (J+1) (fun i => by have := (j i).isLt; omega)
    change ‖interior (base p ρ z) h j - base p ρ z‖ ≤ _ at hd
    exact (norm_sub_le_norm_sub_add_norm_sub (interior (base p ρ z) h j) (base p ρ z) z.val).trans (by linarith [hbase.2])

lemma inside {p : Params} (z : Ball p) (j : Grid p.d J) {h ρ : ℝ} (hR : 0 < p.R) (hρ : 0 ≤ ρ)
    (hρR : ρ ≤ p.R) (hh : 0 ≤ h) (hs : p.d*(h*(J+1 : ℕ))+h ≤ ρ) :
    ∀ v : Point p, ‖v‖ ≤ h → interior (base p ρ z) h j+v ∈ Metric.closedBall 0 p.R :=
  (window z hR hρ hρR hh hs).1 _ (fun i => by have := (j i).isLt; omega)

lemma good_window {p : Params} {s J : ℕ} [NeZero J] (c : Config p s) {γ η : ℝ} (hd : 0 < p.d)
    (hR : 0 < p.R) (hρ : 0 ≤ c.ρ) (hρR : c.ρ ≤ p.R) (hh : 0 < c.h)
    (hs : p.d*(c.h*(J+1 : ℕ))+c.h ≤ c.ρ) (hγ : 0 < γ)
    (htune : p.d*(2*p.L*c.h) ≤ J*(2*(γ/p.d)*c.h)*η)
    (f : Point p → ℝ) (hf : ConvexOn ℝ (Metric.closedBall 0 p.R) f)
    (hL : ∀ x y : Ball p, |f x.val-f y.val| ≤ p.L*dist x y) (z : Ball p) :
    (PMF.uniformOfFintype (Grid p.d J)).toMeasure.real
      {j | ¬Valid c γ f (.inl z) (j,false)} ≤ η := by
  let C := base p c.ρ z
  have hwin := (window z hR hρ hρR hh.le hs).1
  have hpos (i : Fin p.d) (r : {j : Fin p.d // j ≠ i} → Fin J) (k : ℕ) (hk : k ≤ J+1) :
      pos C c.h (fill i r k) ∈ Metric.closedBall 0 p.R := by
    have ha (j : Fin p.d) : fill i r k j ≤ J+1 := by
      by_cases he : j = i
      · simp [fill,he,hk]
      · simp only [fill,dite_eq_right he]
        have := (r ⟨j,he⟩).isLt
        omega
    simpa using hwin _ ha 0 (by simpa using hh.le)
  have hbad := curvature_tail (NeZero.pos J) f C (L := p.L) (h := c.h) (t := 2*(γ/p.d)*c.h)
    (mul_pos (mul_pos (by norm_num) (div_pos hγ (Nat.cast_pos.mpr hd))) hh)
    (fun i r k hk => by
      have h := lip hL (hpos i r (k+1) (by omega)) (hpos i r k (by omega))
      rw [slice_step C c.h i r k,add_sub_cancel_left,norm_smul,axis_norm,Real.norm_of_nonneg hh.le,mul_one] at h
      rwa [slice_step C c.h i r k]) (fun j i => by
      have h := inside z j hR hρ hρR hh.le hs
      apply BatchedOrderTangent.curvature_nonneg hf
      · exact h _ (by simp [norm_smul,axis_norm,Real.norm_of_nonneg hh.le])
      · simpa [sub_eq_add_neg] using h (-(c.h • axis i)) (by simp [norm_smul,axis_norm,Real.norm_of_nonneg hh.le]))
    htune
  apply (measureReal_mono (μ := (PMF.uniformOfFintype (Grid p.d J)).toMeasure) ?_).trans hbad
  intro j hj
  change ¬∀ i, curvature f c.h (interior C c.h j) i ≤ _ at hj
  simpa only [Set.mem_ofPred_eq,not_forall,not_le] using hj

end LongTails.Proofs.BatchedOrderWindow
