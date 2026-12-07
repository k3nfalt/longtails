import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticFiring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def column (a : ℝ) (j i : ι) : ℝ := if i = j then 1 else -a

def fire (a : ℝ) (j : ι) (v : ι → ℝ) : ι → ℝ :=
  fun i => v i - v j * column a j i

omit [Fintype ι] in
lemma fire_self (a : ℝ) (j : ι) (v : ι → ℝ) : fire a j v j = 0 := by
  simp [fire, column]

omit [Fintype ι] in
lemma fire_other (a : ℝ) {i j : ι} (h : i ≠ j) (v : ι → ℝ) :
    fire a j v i = v i + a * v j := by simp [fire, column, h]; ring

lemma fire_sum (a : ℝ) (j : ι) (v : ι → ℝ) :
    ∑ i, fire a j v i = (∑ i, v i) - (1 - ((Fintype.card ι : ℝ) - 1) * a) * v j := by
  classical
  have hcard : (((Finset.univ : Finset ι).erase j).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.cast_sub]
    · simp
    · exact Fintype.card_pos_iff.mpr ⟨j⟩
  have hsum : ∑ i ∈ Finset.univ.erase j, fire a j v i =
      ∑ i ∈ Finset.univ.erase j, (v i + a * v j) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact fire_other a (Finset.ne_of_mem_erase hi) v
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hsum, fire_self,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hv := Finset.sum_erase_add Finset.univ v (Finset.mem_univ j)
  linarith

omit [Fintype ι] in
lemma fire_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ι) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) :
    0 ≤ fire a j v i := by
  by_cases h : i = j
  · subst i; rw [fire_self]
  · rw [fire_other a h]
    exact add_nonneg (hv i) (mul_nonneg ha (hv j))

lemma fire_nonexpansive {a : ℝ} (ha : 0 ≤ a) (hs : ((Fintype.card ι : ℝ) - 1) * a ≤ 1)
    (j : ι) (v w : ι → ℝ) :
    ∑ i, |fire a j v i - fire a j w i| ≤ ∑ i, |v i - w i| := by
  let e := fun i => |v i - w i|
  calc
    _ ≤ ∑ i, fire a j e i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = j
      · subst i; simp [fire_self]
      · rw [fire_other a h v, fire_other a h w, fire_other a h e]
        change |v i + a * v j - (w i + a * w j)| ≤ _
        rw [show v i + a * v j - (w i + a * w j) = (v i - w i) + a * (v j - w j) by ring]
        simpa [e, abs_mul, abs_of_nonneg ha] using abs_add_le (v i - w i) (a * (v j - w j))
    _ ≤ _ := by
      rw [fire_sum]
      exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _))


lemma scalar_predecessor {B δ t : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (ht : δ ≤ t) (ht' : t ≤ 1 / 2) (hscale : Real.log (2 / δ) / B ≤ δ / 2) :
    ∃ q : ℝ, δ / 2 ≤ q ∧ q ≤ t ∧ t - q ≤ Real.log (2 / δ) / B ∧
      Real.sigmoid (-(B * (t - q))) = q := by
  let d := Real.log (2 / δ) / B
  have hd : 0 ≤ d := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)) hB.le
  have hlo : δ / 2 ≤ t - d := by dsimp [d]; linarith
  let f := fun q : ℝ => q + Real.log ((1 - q) / q) / B
  have hpos (q : ℝ) (hq : q ∈ Set.Icc (t - d) t) : 0 < q := by linarith [hq.1]
  have hlt (q : ℝ) (hq : q ∈ Set.Icc (t - d) t) : q < 1 := by linarith [hq.2]
  have hcont : ContinuousOn f (Set.Icc (t - d) t) := by
    apply continuousOn_id.add
    apply ContinuousOn.div_const
    apply ContinuousOn.log
    · exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
        (fun q hq => (hpos q hq).ne')
    · exact fun q hq => (div_pos (sub_pos.mpr (hlt q hq)) (hpos q hq)).ne'
  have htd : 0 < t - d := by linarith
  have hlog : Real.log ((1 - (t - d)) / (t - d)) ≤ Real.log (2 / δ) := by
    apply Real.log_le_log (div_pos (by linarith) htd)
    rw [div_le_div_iff₀ htd hδ]
    nlinarith [mul_nonneg htd.le hδ.le]
  have hleft : f (t - d) ≤ t := by
    have hh := div_le_div_of_nonneg_right hlog hB.le
    dsimp [f, d] at hh ⊢
    linarith
  have hright : t ≤ f t := by
    have h : 1 ≤ (1 - t) / t := by rw [le_div_iff₀ (hδ.trans_le ht)]; linarith
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg h) hB.le)
  obtain ⟨q, hq, hf⟩ := intermediate_value_Icc (by linarith : t - d ≤ t) hcont ⟨hleft, hright⟩
  refine ⟨q, hlo.trans hq.1, hq.2, ?_, ?_⟩
  · change t - q ≤ d
    linarith [hq.1]
  · change q + Real.log ((1 - q) / q) / B = t at hf
    have he : B * (t - q) = Real.log ((1 - q) / q) := by
      field_simp at hf
      linarith
    rw [Real.sigmoid_def, neg_neg, he,
      Real.exp_log (div_pos (sub_pos.mpr (hlt q hq)) (hpos q hq))]
    field_simp [(hpos q hq).ne']
    ring


noncomputable def scoreStep (a B : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  v i + ∑ j, Real.sigmoid (-(B * v j)) * column a j i

lemma sigmoid_neg_le_exp (t : ℝ) : Real.sigmoid (-t) ≤ Real.exp (-t) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

lemma reverse_step_positive (a B δ : ℝ) (j : ι) (v : ι → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : ((Fintype.card ι : ℝ) - 1) * a ≤ 1)
    (hB : 0 < B) (hδ : 0 < δ) (hj : δ ≤ v j) (hj' : v j ≤ 1 / 2)
    (hmin : ∀ i ≠ j, -(a * δ / 4) ≤ v i) (hscale : Real.log (2 / δ) / B ≤ δ / 2) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ w i) ∧ δ / 2 ≤ Real.sigmoid (-(B * w j)) ∧
      (∑ i, |w i - fire a j v i|) ≤ 2 * Real.log (2 / δ) / B ∧
      ∀ i, |scoreStep a B w i - v i| ≤ (Fintype.card ι : ℝ) * Real.exp (-(B * a * δ / 4)) := by
  classical
  obtain ⟨q, hq, hqt, hdist, he⟩ := scalar_predecessor hB hδ hj hj' hscale
  let w := fun i => v i - q * column a j i
  have hjw : w j = v j - q := by simp [w, column]
  have hwq : Real.sigmoid (-(B * w j)) = q := hjw ▸ he
  have hghost (i : ι) (hi : i ≠ j) :
      Real.sigmoid (-(B * w i)) ≤ Real.exp (-(B * a * δ / 4)) := by
    apply (sigmoid_neg_le_exp _).trans
    apply Real.exp_le_exp.mpr
    have hwi : w i = v i + a * q := by simp [w, column, hi]; ring
    rw [hwi]
    have hab : a * δ / 4 ≤ v i + a * q := by
      nlinarith [hmin i hi, mul_le_mul_of_nonneg_left hq ha]
    nlinarith [mul_le_mul_of_nonneg_left hab hB.le]
  have hwp (i : ι) : 0≤w i := by
    by_cases hi : i=j
    · simpa only [hi,hjw] using sub_nonneg.mpr hqt
    · have hw : w i=v i+a*q := by simp [w,column,hi]; ring
      rw [hw]
      nlinarith only [hmin i hi,mul_le_mul_of_nonneg_left hq ha,mul_nonneg ha hδ.le]
  refine ⟨w, hwp,hwq ▸ hq, ?_, fun i => ?_⟩
  · have hw (i : ι) : |w i - fire a j v i| = (v j - q) * |column a j i| := by
      dsimp only [w, fire]
      rw [show v i - q * column a j i - (v i - v j * column a j i) =
        (v j - q) * column a j i by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hqt)]
    have hcol : ∑ i, |column a j i| ≤ 2 := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
      have heq : (∑ i ∈ (Finset.univ : Finset ι).erase j, |column a j i|) =
          ∑ _i ∈ (Finset.univ : Finset ι).erase j, a := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [column, Finset.ne_of_mem_erase hi, abs_of_nonneg ha]
      rw [heq]
      have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
      simp [column, Finset.card_erase_of_mem, Nat.cast_sub hcard] at *
      linarith
    simp_rw [hw]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (v j - q) * 2 := mul_le_mul_of_nonneg_left hcol (sub_nonneg.mpr hqt)
      _ ≤ (Real.log (2 / δ) / B) * 2 := by linarith only [hdist]
      _ = _ := by ring
  · have hs : scoreStep a B w i - v i =
        ∑ k ∈ Finset.univ.erase j, Real.sigmoid (-(B * w k)) * column a k i := by
      rw [scoreStep, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hwq]
      dsimp only [w]
      ring
    rw [hs]
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase j, |Real.sigmoid (-(B * w k)) * column a k i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase j, Real.exp (-(B * a * δ / 4)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
        have hkcol : |column a k i| ≤ 1 := by
          by_cases hik : i = k <;> simp [column, hik, abs_of_nonneg ha, ha']
        simpa using mul_le_mul (hghost k (Finset.ne_of_mem_erase hk)) hkcol
          (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _

lemma reverse_step (a B δ : ℝ) (j : ι) (v : ι → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : ((Fintype.card ι : ℝ) - 1) * a ≤ 1)
    (hB : 0 < B) (hδ : 0 < δ) (hj : δ ≤ v j) (hj' : v j ≤ 1 / 2)
    (hmin : ∀ i ≠ j, -(a * δ / 4) ≤ v i) (hscale : Real.log (2 / δ) / B ≤ δ / 2) :
    ∃ w : ι → ℝ, δ / 2 ≤ Real.sigmoid (-(B * w j)) ∧
      (∑ i, |w i - fire a j v i|) ≤ 2 * Real.log (2 / δ) / B ∧
      ∀ i, |scoreStep a B w i - v i| ≤ (Fintype.card ι : ℝ) * Real.exp (-(B * a * δ / 4)) := by
  obtain ⟨w,_,hw⟩ := reverse_step_positive a B δ j v ha ha' hc hB hδ hj hj' hmin hscale
  exact ⟨w,hw⟩

end LongTails.Proofs.SeparableLogisticFiring
