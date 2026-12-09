import LongTails.Proofs.SimplexCover
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.Compact

namespace LongTails.Proofs.SeparableLogisticBoxShooting

open Set

private lemma box_fixed_point {ι : Type*} [Fintype ι]
    (f : C(Icc (0 : ι → ℝ) 1, Icc (0 : ι → ℝ) 1)) : ∃ x, f x = x := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let c : ℝ := n + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let S := Convexity.StdSimplex ℝ (Fin (n+1))
  let decode (y : S) : Icc (0 : ι → ℝ) 1 :=
    ⟨fun i => min 1 (c * y.weights (e i).succ),
      fun i => le_min zero_le_one (mul_nonneg hc.le (y.weights_nonneg _)),
      fun _ => min_le_left ..⟩
  have hd : Continuous decode :=
    Continuous.subtype_mk (continuous_pi fun i =>
      continuous_const.min (continuous_const.mul
        (Convexity.StdSimplex.continuous_weights_apply ℝ (e i).succ))) _
  let a (y : S) (i : Fin n) := (f (decode y)).val (e.symm i) / c
  have ha (i : Fin n) : Continuous (fun y => a y i) :=
    ((continuous_apply _).comp (continuous_subtype_val.comp (f.continuous.comp hd))).div_const c
  let w (y : S) : Fin (n+1) → ℝ := Fin.cons (1 - ∑ i, a y i) (a y)
  have wc (j : Fin (n+1)) : Continuous (fun y => w y j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_const.sub (continuous_finsetSum _ fun i _ => ha i)
    · exact ha i
  have wn (y : S) (j : Fin (n+1)) : 0 ≤ w y j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · change 0 ≤ 1 - ∑ i, (f (decode y)).val (e.symm i) / c
      rw [← Finset.sum_div]
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hc).mpr
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => (f (decode y)).property.2 (e.symm i))
      simpa [c] using h.trans (show (∑ _ : Fin n, (1 : ℝ)) ≤ 1 * c by simp [c])
    · exact div_nonneg ((f (decode y)).property.1 _) hc.le
  have ws (y : S) : ∑ j, w y j = 1 := by
    rw [Fin.sum_univ_succ]
    change 1 - (∑ i, a y i) + (∑ i, a y i) = 1
    ring
  let C (j : Fin (n+1)) := {y : S | w y j ≤ y.weights j}
  have closed (j) : IsClosed (C j) :=
    isClosed_le (wc j) (Convexity.StdSimplex.continuous_weights_apply ℝ j)
  have cover (y : S) : ∃ j, 0 < y.weights j ∧ y ∈ C j := by
    by_contra! bad
    have le (j) : y.weights j ≤ w y j := by
      by_cases pos : 0 < y.weights j
      · exact (lt_of_not_ge (bad j pos)).le
      · exact (le_of_not_gt pos).trans (wn y j)
    have pos : ∃ j, 0 < y.weights j := by
      by_contra! h
      have z := Finset.sum_eq_zero (s := Finset.univ) fun j _ =>
        le_antisymm (h j) (y.weights_nonneg j)
      rw [y.total_of_fintype] at z
      norm_num at z
    obtain ⟨j, hj⟩ := pos
    have strict := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le i)
      ⟨j, Finset.mem_univ _, lt_of_not_ge (bad j hj)⟩
    rw [ws, y.total_of_fintype] at strict
    exact strict.false
  obtain ⟨y, hy⟩ := LongTails.Proofs.SimplexCover.common_point C closed cover
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hy i)).mp
    ((ws y).trans y.total_of_fintype.symm)
  refine ⟨decode y, Subtype.ext (funext fun i => ?_)⟩
  have coordinate := eq (e i).succ (Finset.mem_univ _)
  change (f (decode y)).val (e.symm (e i)) / c = y.weights (e i).succ at coordinate
  rw [e.symm_apply_apply] at coordinate
  change (f (decode y)).val i = min 1 (c * y.weights (e i).succ)
  rw [← coordinate, mul_div_cancel₀ _ hc.ne']
  exact (min_eq_right ((f (decode y)).property.2 i)).symm

lemma zero {ι : Type*} [Fintype ι]
    (F : Icc (0:ι→ℝ) 1 → ι → ℝ) (cont : Continuous F)
    (left : ∀ x i, x.val i=0 → 0 ≤ F x i)
    (right : ∀ x i, x.val i=1 → F x i ≤ 0) :
    ∃ x, ∀ i, F x i=0 := by
  classical
  let box := Icc (0:ι→ℝ) 1
  let g (x : box) (i : ι) := max 0 (min 1 (x.val i+F x i))
  have mem (x : box) : g x ∈ box := by
    constructor
    · exact fun i=>le_max_left ..
    · exact fun i=>max_le zero_le_one (min_le_left ..)
  let f : C(box,box) := ⟨fun x=>⟨g x,mem x⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min (((continuous_apply i).comp continuous_subtype_val).add
      ((continuous_apply i).comp cont)))⟩
  obtain ⟨x,fix⟩ := box_fixed_point f
  refine ⟨x,fun i=>?_⟩
  have id : max 0 (min 1 (x.val i+F x i))=x.val i := congrArg (fun z : box=>z.val i) fix
  rcases lt_trichotomy (F x i) 0 with neg | done | pos
  · have xp : 0<x.val i := lt_of_le_of_ne (x.property.1 i) (fun h=>(neg.not_ge (left x i h.symm)))
    have b : max 0 (min 1 (x.val i+F x i)) < x.val i := max_lt xp ((min_le_right ..).trans_lt (by linarith only [neg]))
    exact (b.ne id).elim
  · exact done
  · have xu : x.val i<1 := lt_of_le_of_ne (x.property.2 i) (fun h=>pos.not_ge (right x i h))
    have b : x.val i < min 1 (x.val i+F x i) := lt_min xu (by linarith only [pos])
    exact (b.not_ge ((le_max_right 0 _).trans_eq id)).elim

end LongTails.Proofs.SeparableLogisticBoxShooting
