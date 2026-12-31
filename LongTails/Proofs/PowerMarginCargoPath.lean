import LongTails.Proofs.PowerMarginCharge
import LongTails.Proofs.PowerMarginFields

open Real Finset
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginCargoPath

open PowerMarginHash PowerMarginMesh PowerMarginCarrier PowerMarginFields PowerMarginCharge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d m n b : ℕ} [NeZero b] {h L : ℝ} {p q : Path b d E}

noncomputable def part (p : Path b d E) (h : ℝ) (u : Tags m d n) :=
  cut p h (first h p.z u.1) (if 1 ≤ h then 0 else first (2*h) p.z u.2)

lemma part_bound (hh : 0 < h) (hL : 0 ≤ L) (hs : Stable p L) (u : Tags m d n) :
    ‖part p h u‖ ≤ L*(12*h) := cut_size hh hL hs _ _

lemma part_equal {i : Fin b} (he : ∀ j ≤ i, p.x j = q.x j ∧ p.z j = q.z j ∧ p.P j = q.P j)
    {u : Tags m d n} (hu : atom h u (p.z i) ≠ 0) : part p h u = part q h u := by
  obtain ⟨ha,hb⟩ := reached p.z u.1 i (left_ne_zero_of_mul hu)
  obtain ⟨hc,hd⟩ := reached p.z u.2 i (right_ne_zero_of_mul hu)
  have hz := fun j hj => (he j hj).2.1
  unfold part
  rw [← first_equal hz _ hb ha,← first_equal hz _ hd hc]
  have hs : (if 1 ≤ h then 0 else first (2*h) p.z u.2) ≤ i := by
    split; exact Fin.zero_le _; exact hd
  unfold cut
  rw [(he _ hb).1,(he _ hs).1,hz _ hb,hz _ hs,(he _ (max_le hb hs)).2.2]

noncomputable def take (m n : ℕ) (p : Path b d E) (h : ℝ) (i : Fin b) :=
  ∑ u : Tags m d n, atom h u (p.z i)^2 • part p h u

lemma take_eq (p : Path b d E) (hh : h < 1) (m n : ℕ) (i : Fin b) :
    take m n p h i = estimate m n p h i := by
  simp only [take,Fintype.sum_prod_type,atom,part,mul_pow,ite_eq_right (not_le.mpr hh),
    estimate,charge]

lemma take_last (hp : p.x 0 = 0) (hn : √d < (n:ℝ)*1) (m : ℕ) (i : Fin b) :
    p.P i (take m n p 1 i) = p.P i (avg m n p 1 i) := by
  have ht := total (show (0:ℝ) < 2*1 by norm_num) (show √d < (n:ℝ)*(2*1) by linarith)
    (p.z_small i) m
  rw [mul_one] at ht
  rw [take,Fintype.sum_prod_type]
  simp only [atom,part,ite_eq_left le_rfl,mul_pow,
    ← sum_smul,← mul_sum,ht,mul_one,avg,map_sum,map_smul]
  apply sum_congr rfl
  intro j _
  by_cases hh : weight 1 (p.z i) j = 0
  · simp [hh]
  have ht' := (reached p.z j i hh).2
  have hb : ‖p.z (first 1 p.z j) - p.z 0‖ ≤ 12*1 :=
    (norm_sub_le _ _).trans (by linarith only [p.z_small (first 1 p.z j),p.z_small 0])
  rw [cut,ite_eq_left hb,max_eq_left (Fin.zero_le _),hp,sub_zero,p.nested _ _ ht']

end LongTails.Proofs.PowerMarginCargoPath
