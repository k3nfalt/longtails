import LongTails.Proofs.SeparableLogisticFourPoint.FourBox
import LongTails.Proofs.SeparableLogisticBoxInverse

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def off (K : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, K i j*q j

omit [DecidableEq ι] in
lemma box_fixed_subtype (l u : ι → ℝ) (hlu : l ≤ u)
    (f : C(Set.Icc l u, Set.Icc l u)) : ∃ q, f q = q := by
  let box := Set.Icc (0 : ι → ℝ) 1
  let q (x : box) (i : ι) := l i+x.val i*(u i-l i)
  have inside (x : box) : q x ∈ Set.Icc l u := by
    refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg (x.property.1 i) (sub_nonneg.mpr (hlu i))),?_⟩
    intro i
    dsimp only [q]
    linarith only [mul_le_mul_of_nonneg_right (show x.val i ≤ 1 from x.property.2 i) (sub_nonneg.mpr (hlu i))]
  let Q (x : box) : Set.Icc l u := ⟨q x,inside x⟩
  have qc : Continuous q := continuous_pi fun i =>
    continuous_const.add (((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
  have Qc : Continuous Q := qc.subtype_mk _
  let G (x : box) (i : ι) := (f (Q x)).val i-q x i
  have gc : Continuous G := (continuous_subtype_val.comp (f.continuous.comp Qc)).sub qc
  obtain ⟨x,hx⟩ := SeparableLogisticBoxShooting.zero G gc
    (by intro x i hi; apply sub_nonneg.mpr
        exact (show q x i=l i by simp [q,hi]).le.trans ((f (Q x)).property.1 i))
    (by intro x i hi; apply sub_nonpos.mpr
        exact ((f (Q x)).property.2 i).trans_eq (by dsimp only [q]; rw [hi]; ring))
  exact ⟨Q x,Subtype.ext (funext fun i => sub_eq_zero.mp (hx i))⟩

omit [DecidableEq ι] in
lemma box_fixed_continuous (l u : ι → ℝ) (hlu : l ≤ u) (F : (ι → ℝ) → (ι → ℝ))
    (hmap : Set.MapsTo F (Set.Icc l u) (Set.Icc l u))
    (hcont : ∀ q ∈ Set.Icc l u, ∀ i, ContinuousAt (fun r => F r i) q) :
    ∃ q ∈ Set.Icc l u, F q = q := by
  let f (q : Set.Icc l u) : Set.Icc l u := ⟨F q.val,hmap q.property⟩
  have fc : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x =>
    continuousAt_pi.mpr fun i => (hcont x.val x.property i).comp continuous_subtype_val.continuousAt) _
  obtain ⟨q,fix⟩ := box_fixed_subtype l u hlu ⟨f,fc⟩
  exact ⟨q.val,q.property,congrArg Subtype.val fix⟩

lemma continuousAt_odds {x : ℝ} (hx : 0 < x) (hu : x < 1) : ContinuousAt odds x := by
  unfold odds
  exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id hx.ne').log
    (div_pos (sub_pos.mpr hu) hx).ne'

lemma continuous_off (K : ι → ι → ℝ) (i : ι) : Continuous (fun q => off K q i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

lemma off_lower (K : ι → ι → ℝ) (q : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hq : ∀ j, 0 ≤ q j) (i j : ι) (h : j ≠ i) : K i j*q j ≤ off K q i := by
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hK i k) (hq k)) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

lemma off_upper (K : ι → ι → ℝ) (q : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (i : ι) {d : ℝ} (hq : ∀ j ≠ i, q j ≤ d) :
    off K q i ≤ (∑ j ∈ Finset.univ.erase i,K i j)*d := by
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (hq k (Finset.mem_erase.mp hk).1) (hK i k)

end LongTails.Proofs.SeparableLogisticGramInverse
