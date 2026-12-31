import LongTails.Proofs.PowerMarginCargoPath

open Real Finset
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginCargoPath

open PowerMarginHash PowerMarginMesh PowerMarginCarrier PowerMarginFields PowerMarginCharge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d m n b : ℕ} [NeZero b] {L : ℝ} {p q : Path b d E}

noncomputable def band (l : ℕ) (i : Fin (l+1)) := 2^i.val*(1/2:ℝ)^l

lemma band_pos (l : ℕ) (i : Fin (l+1)) : 0 < band l i := by unfold band; positivity

lemma band_end (l : ℕ) : band l (Fin.last l) = 1 := by
  rw [band,Fin.val_last,←mul_pow]
  norm_num

lemma band_lt (l : ℕ) (i : Fin l) : band l i.castSucc < 1 := by
  rw [← band_end l,band,band]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) i.isLt) (by positivity)

lemma band_le (l : ℕ) (i : Fin (l+1)) : band l i ≤ 1 := by
  refine Fin.lastCases (by rw [band_end]) (fun j => (band_lt _ j).le) i

lemma band_min (l : ℕ) (i : Fin (l+1)) : (1/2:ℝ)^l ≤ band l i :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma accuracy (hp : p.x 0 = 0) (hL : 0 ≤ L) (hs : Stable p L) {l : ℕ}
    (hn : √d < (n:ℝ)*(1/2:ℝ)^l) (m : ℕ) (i : Fin b) :
    ‖p.P i ((∑ j : Fin (l+1), take m n p (band l j) i) - p.x i)‖ ≤
      L*(4*(1/2:ℝ)^l)+(4*l+2)*(b:ℝ)^2*(4/5:ℝ)^m := by
  have h := stack_error p (by positivity) hn hL hs m i l
  have ht (j : Fin l) : take m n p (band l j.castSucc) i =
      estimate m n p (2^j.val*(1/2:ℝ)^l) i := take_eq p (band_lt l j) m n i
  have he : √d < (n:ℝ)*1 :=
    hn.trans_le (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
      (by positivity))
  rw [Fin.sum_univ_castSucc,add_comm,band_end,map_sub,map_add,take_last hp he]
  simp_rw [ht]
  rw [Fin.sum_univ_eq_sum_range (fun j => estimate m n p (2^j*(1/2:ℝ)^l) i)]
  unfold stack at h
  rw [←mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,map_sub,map_add] at h
  exact h

end LongTails.Proofs.PowerMarginCargoPath
