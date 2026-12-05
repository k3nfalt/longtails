import FixedPointTheorems.brouwer

namespace LongTails.Proofs.SeparableLogisticBoxShooting

open Set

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
  have cv : Convex ℝ box := convex_Icc ..
  have compact : IsCompact box := isCompact_Icc
  have ne : Set.Nonempty box := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨x,fix⟩ := brouwer_fixed_point box cv compact ne f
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
