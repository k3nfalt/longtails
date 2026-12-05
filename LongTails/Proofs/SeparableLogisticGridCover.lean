import LongTails.Proofs.SeparableLogisticCornerGrid
import LongTails.Proofs.SeparableLogisticCornerBounds

namespace LongTails.Proofs.SeparableLogisticGridCover

open SeparableLogisticCornerBoxes SeparableLogisticCornerGrid SeparableLogisticCornerBounds

lemma midpoint {v : ℝ} {s : Span} (h : fits v (actual s)) :
    ∃ o,fits v (actual (halve s o)) := by
  by_cases ho : v≤((actual (halve s false)).hi:ℝ)
  · exact ⟨false,h.1,ho⟩
  · exact ⟨true,le_of_not_ge ho,h.2⟩

lemma nonneg_half {v : ℝ} {s : Span} (h : fits v (actual s)) (hp : 0≤(actual s).lo) (o : Bool) :
    0≤(actual (halve s o)).lo := by
  have hm : (0:ℚ)<M := by norm_num [M]
  have hl : (0:ℤ)≤s.l := by
    change 0≤(s.l:ℚ)/M at hp
    rw [le_div_iff₀ hm,zero_mul] at hp
    exact_mod_cast hp
  have hb : (actual s).lo≤(actual s).hi := by exact_mod_cast h.1.trans h.2
  have hh : s.l≤s.h := by exact_mod_cast (div_le_div_iff_of_pos_right hm).mp hb
  cases o with
  | false => exact hp
  | true =>
    apply div_nonneg _ hm.le
    exact_mod_cast Int.ediv_nonneg (by omega : 0≤s.l+s.h) (by decide : (0:ℤ)≤2)

lemma split_box {v : Values} {g : Grid} (h : Fits v (box g)) (hp : Positive (box g)) :
    ∃ o,Fits v (box (cut g o)) ∧ Positive (box (cut g o)) := by
  obtain ⟨hx,hy,ht,ha,hb⟩ := h
  obtain ⟨px,py,pt,pa,pb⟩ := hp
  change fits v.x (actual g.x) at hx
  change fits v.y (actual g.y) at hy
  change fits v.t (actual g.t) at ht
  change fits v.a (actual g.a) at ha
  change fits v.b (actual g.b) at hb
  unfold cut
  dsimp only
  split
  · obtain ⟨o,ho⟩ := midpoint hx
    exact ⟨o,⟨ho,hy,ht,ha,hb⟩,nonneg_half hx px o,py,pt,pa,pb⟩
  split
  · obtain ⟨o,ho⟩ := midpoint hy
    exact ⟨o,⟨hx,ho,ht,ha,hb⟩,px,nonneg_half hy py o,pt,pa,pb⟩
  split
  · obtain ⟨o,ho⟩ := midpoint ht
    exact ⟨o,⟨hx,hy,ho,ha,hb⟩,px,py,nonneg_half ht pt o,pa,pb⟩
  split
  · obtain ⟨o,ho⟩ := midpoint ha
    exact ⟨o,⟨hx,hy,ht,ho,hb⟩,px,py,pt,nonneg_half ha pa o,pb⟩
  · obtain ⟨o,ho⟩ := midpoint hb
    exact ⟨o,⟨hx,hy,ht,ha,ho⟩,px,py,pt,pa,nonneg_half hb pb o⟩

end LongTails.Proofs.SeparableLogisticGridCover
