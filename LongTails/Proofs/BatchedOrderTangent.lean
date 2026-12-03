import LongTails.Proofs.BatchedOrderGrid
import LongTails.Proofs.BatchedOrderVote

open Finset
open scoped RealInnerProductSpace
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderGrid

namespace LongTails.Proofs.BatchedOrderTangent

open BatchedOrderStencil BatchedOrderGrid

noncomputable def slope {d : ℕ} (f : Pt d → ℝ) (y : Pt d) (h : ℝ) : Pt d :=
  WithLp.toLp 2 (fun i => (f (y+h • axis i) - f (y-h • axis i))/(2*h))

lemma curvature_nonneg {d : ℕ} {f : Pt d → ℝ} {S : Set (Pt d)} (hf : ConvexOn ℝ S f)
    {y : Pt d} {h : ℝ} (i : Fin d) (hp : y+h • axis i ∈ S) (hm : y-h • axis i ∈ S) :
    0 ≤ curvature f h y i := by
  have hl := BatchedOrderLocalization.affine_lower hf y (h • axis i) hp hm
    (f y-f (y-h • axis i)) 0 (by ring_nf; exact le_rfl)
  dsimp [curvature]
  linarith

lemma model {d : ℕ} (hd : 0 < d) {f : Pt d → ℝ} {S : Set (Pt d)} (hf : ConvexOn ℝ S f)
    {y : Pt d} {h γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) (hball : ∀ v, ‖v‖ ≤ h → y+v ∈ S)
    (hc : ∀ i, curvature f h y i ≤ 2*(γ/d)*h)
    (v : Pt d) (hv : ‖v‖ ≤ h/d) :
    |f (y+v)-f y-⟪slope f y h,v⟫| ≤ γ*‖v‖ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdv := (le_div_iff₀ hd').mp hv
  have hvh : ‖v‖ ≤ h := by nlinarith [mul_le_mul_of_nonneg_left hd1 (norm_nonneg v)]
  have hy : y ∈ S := by simpa using hball 0 (by simpa using hh.le)
  let g := slope f y h
  have hst (i : Fin d) (a : ℝ) (ha : a ∈ ({-h,h} : Set ℝ)) :
      y + a • axis i ∈ S ∧ f (y + a • axis i) ≤ f y + ⟪g,a • axis i⟫ + γ/d*h := by
    have hcur := hc i
    dsimp only [curvature] at hcur
    have hg : ⟪g,axis i⟫ = (f (y+h • axis i) - f (y-h • axis i))/(2*h) :=
      EuclideanSpace.inner_basisFun_real (Fin d) g i
    have he := (div_mul_cancel₀ (f (y+h • axis i) - f (y-h • axis i)) (by positivity : 2*h ≠ 0))
    rcases ha with ha | ha <;> rcases ha with rfl
    · refine ⟨hball _ (by simp [norm_smul, axis_norm, Real.norm_of_nonneg hh.le]),?_⟩
      rw [real_inner_smul_right,hg,neg_smul,←sub_eq_add_neg]
      nlinarith only [hcur,he]
    · refine ⟨hball _ (by simp [norm_smul,axis_norm,Real.norm_of_nonneg hh.le]),?_⟩
      rw [real_inner_smul_right,hg]
      nlinarith only [hcur,he]
  have ha := cross_accuracy hf hy g hh (div_nonneg hγ hd'.le) hst v (by linarith) (hball v hvh)
    (by simpa [sub_eq_add_neg] using hball (-v) (by simpa using hvh))
  convert ha using 1
  field_simp

lemma slope_norm {d : ℕ} {y g : Pt d} {h γ L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (f : Pt d → ℝ) (hmodel : ∀ v, ‖v‖ ≤ h → |f (y+v)-f y-⟪g,v⟫| ≤ γ*‖v‖)
    (hlip : ∀ v, ‖v‖ ≤ h → |f (y+v)-f y| ≤ L*‖v‖) : ‖g‖ ≤ L+γ := by
  by_cases hz : g = 0
  · simp [hz,add_nonneg hL hγ]
  let t := h/‖g‖
  have hg := norm_pos_iff.mpr hz
  have ht : 0 < t := div_pos hh hg
  have hn : ‖t • g‖ = h := by rw [norm_smul, Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ hg.ne']
  have hi : ⟪g,t • g⟫ = h*‖g‖ := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_mul_norm,← mul_assoc, div_mul_cancel₀ _ hg.ne']
  have h₁ := (abs_le.mp (hmodel _ hn.le)).1
  have h₂ := (abs_le.mp (hlip _ hn.le)).2
  rw [hn,hi] at h₁
  rw [hn] at h₂
  exact le_of_mul_le_mul_left (by linarith : h*‖g‖ ≤ h*(L+γ)) hh

lemma probe_sign {p : Params} {y g v : Point p} {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ)
    (hv : ‖v‖ ≤ 3) (f : Point p → ℝ) (hy : y ∈ Metric.closedBall 0 p.R)
    (hz : y+t • v ∈ Metric.closedBall 0 p.R)
    (hmodel : |f (y+t • v) - f y - ⟪g,t • v⟫| ≤ γ*‖t • v‖) (b : Bool)
    (hb : let q := probe p y t v
          BatchedOrderVote.valid (f q.1.val) (f q.2.val) (γ*dist q.1 q.2) b) :
    if b then -(6*γ) ≤ ⟪g,v⟫ else ⟪g,v⟫ ≤ 6*γ := by
  have hd : dist y (y+t • v) = t*‖v‖ := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
  simp only [probe,feasible,dite_eq_left hy,dite_eq_left hz,Subtype.dist_eq] at hb
  rw [hd] at hb
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at hmodel
  have h := mul_le_mul_of_nonneg_left hv (mul_nonneg hγ ht.le)
  cases b
  · change f (y+t • v) ≤ f y + γ*(t*‖v‖) at hb
    exact le_of_mul_le_mul_left (by linarith [(abs_le.mp hmodel).1] : t*⟪g,v⟫ ≤ t*(6*γ)) ht
  · change f y ≤ f (y+t • v) + γ*(t*‖v‖) at hb
    exact le_of_mul_le_mul_left (by linarith [(abs_le.mp hmodel).2] : t*(-(6*γ)) ≤ t*⟪g,v⟫) ht

end LongTails.Proofs.BatchedOrderTangent
