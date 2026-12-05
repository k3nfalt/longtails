import LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticRingFiring

open LongTails.Proofs.SeparableLogisticFiring (scalar_predecessor sigmoid_neg_le_exp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Coupled (G : ι → ι → ℝ) (f σ : ℝ) : Prop where
  diag : ∀ i, G i i = 1
  symm : ∀ i j, G i j = G j i
  low : ∀ i j, i ≠ j → G j i ≤ -f
  bound : ∀ i j, |G j i| ≤ 1
  sum : ∀ j, ∑ i, G j i = 1-σ
  pos : 0 ≤ f
  cap : σ ≤ 1

structure Linked (G : ι → ι → ℝ) (f σ : ℝ) : Prop where
  diag : ∀ i, G i i = 1
  symm : ∀ i j, G i j = G j i
  low : ∀ i j, i ≠ j → G j i ≤ -f
  bound : ∀ i j, |G j i| ≤ 1
  sum : ∀ j, 1-σ ≤ ∑ i, G j i
  pos : 0 ≤ f
  cap : σ ≤ 1

omit [DecidableEq ι] in
lemma Coupled.linked {G : ι → ι → ℝ} {f σ : ℝ} (h : Coupled G f σ) : Linked G f σ :=
  ⟨h.diag,h.symm,h.low,h.bound,fun j => (h.sum j).ge,h.pos,h.cap⟩

instance {G : ι → ι → ℝ} {f σ : ℝ} : Coe (Coupled G f σ) (Linked G f σ) := ⟨Coupled.linked⟩

def fire (G : ι → ι → ℝ) (j : ι) (v : ι → ℝ) : ι → ℝ :=
  fun i => v i - v j * G j i

omit [DecidableEq ι] in
lemma fire_self {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (j : ι) (v : ι → ℝ) :
    fire G j v j = 0 := by
  simp [fire, hG.diag]

omit [DecidableEq ι] in
lemma off_nonpos {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) {i j : ι} (h : i ≠ j) :
    G j i ≤ 0 := (hG.low i j h).trans (by linarith [hG.pos])

omit [DecidableEq ι] in
lemma fire_sum {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (j : ι) (v : ι → ℝ)
    (hv : 0 ≤ v j) : ∑ i, fire G j v i ≤ (∑ i, v i) - (1-σ) * v j := by
  simp only [fire, Finset.sum_sub_distrib, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (hG.sum j) hv]

lemma fire_nonneg {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (j : ι) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (i : ι) : 0 ≤ fire G j v i := by
  by_cases h : i = j
  · subst i; rw [fire_self hG]
  · have := mul_nonneg (hv j) (neg_nonneg.mpr (off_nonpos hG h))
    dsimp only [fire]
    linarith [hv i]

omit [DecidableEq ι] in
lemma fire_raise {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) {i j : ι} (h : i ≠ j)
    {v : ι → ℝ} (hv : 0 ≤ v j) : v i + f * v j ≤ fire G j v i := by
  have := mul_le_mul_of_nonneg_left (hG.low i j h) hv
  dsimp only [fire]
  linarith

lemma fire_nonexpansive {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ)
    (j : ι) (v w : ι → ℝ) :
    ∑ i, |fire G j v i - fire G j w i| ≤ ∑ i, |v i - w i| := by
  let e := fun i => |v i - w i|
  calc
    _ ≤ ∑ i, fire G j e i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = j
      · subst i; simp [fire_self hG]
      · dsimp only [fire, e]
        rw [show v i - v j * G j i - (w i - w j * G j i) = (v i - w i) + (v j - w j) * (-G j i) by ring]
        have h0 := neg_nonneg.mpr (off_nonpos hG h)
        have := abs_add_le (v i - w i) ((v j - w j) * (-G j i))
        rw [abs_mul, abs_of_nonneg h0] at this
        linarith
    _ ≤ _ := by
      exact (fire_sum hG j e (abs_nonneg _)).trans
        (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hG.cap) (abs_nonneg _)))

noncomputable def scoreStep (G : ι → ι → ℝ) (B : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  v i + ∑ j, Real.sigmoid (-(B * v j)) * G j i

lemma column_sum {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (j : ι) :
    ∑ i, |G j i| ≤ 2 := by
  have h (i : ι) : |G j i| = (if i = j then 2 else 0) - G j i := by
    by_cases hi : i = j
    · subst i; simp [hG.diag]; norm_num
    · simp [hi, abs_of_nonpos (off_nonpos hG hi)]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ite_true]
  linarith [hG.sum j, hG.cap]

lemma reverse_step_positive {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (B δ : ℝ) (j : ι)
    (v : ι → ℝ) (hB : 0 < B) (hδ : 0 < δ) (hj : δ ≤ v j) (hj' : v j ≤ 1 / 2)
    (hmin : ∀ i ≠ j, -(f * δ / 4) ≤ v i) (hscale : Real.log (2 / δ) / B ≤ δ / 2) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ w i) ∧ δ / 2 ≤ Real.sigmoid (-(B * w j)) ∧
      (∑ i, |w i - fire G j v i|) ≤ 2 * Real.log (2 / δ) / B ∧
      ∀ i, |scoreStep G B w i - v i| ≤ (Fintype.card ι : ℝ) * Real.exp (-(B * f * δ / 4)) := by
  classical
  obtain ⟨q, hq, hqt, hdist, he⟩ := scalar_predecessor hB hδ hj hj' hscale
  let w := fun i => v i - q * G j i
  have hjw : w j = v j - q := by simp [w, hG.diag]
  have hwq : Real.sigmoid (-(B * w j)) = q := hjw ▸ he
  have hq0 : 0 ≤ q := by linarith
  have hraise (i : ι) (hi : i ≠ j) : v i + f * q ≤ w i := by
    have := mul_le_mul_of_nonneg_left (hG.low i j hi) hq0
    dsimp only [w]
    linarith
  have hfq : f * δ / 2 ≤ f * q := by
    have := mul_le_mul_of_nonneg_left hq hG.pos
    linarith
  have hghost (i : ι) (hi : i ≠ j) :
      Real.sigmoid (-(B * w i)) ≤ Real.exp (-(B * f * δ / 4)) := by
    apply (sigmoid_neg_le_exp _).trans
    apply Real.exp_le_exp.mpr
    have hab : f * δ / 4 ≤ w i := by linarith [hmin i hi, hraise i hi, hfq]
    nlinarith [mul_le_mul_of_nonneg_left hab hB.le]
  have hwp (i : ι) : 0≤w i := by
    by_cases hi : i=j
    · simpa only [hi,hjw] using sub_nonneg.mpr hqt
    · linarith [hmin i hi, hraise i hi, hfq, mul_nonneg hG.pos hδ.le]
  refine ⟨w, hwp,hwq ▸ hq, ?_, fun i => ?_⟩
  · have hw (i : ι) : |w i - fire G j v i| = (v j - q) * |G j i| := by
      dsimp only [w, fire]
      rw [show v i - q * G j i - (v i - v j * G j i) =
        (v j - q) * G j i by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hqt)]
    simp_rw [hw]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (v j - q) * 2 := mul_le_mul_of_nonneg_left (column_sum hG j) (sub_nonneg.mpr hqt)
      _ ≤ (Real.log (2 / δ) / B) * 2 := by linarith only [hdist]
      _ = _ := by ring
  · have hs : scoreStep G B w i - v i =
        ∑ k ∈ Finset.univ.erase j, Real.sigmoid (-(B * w k)) * G k i := by
      rw [scoreStep, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hwq]
      dsimp only [w]
      ring
    rw [hs]
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase j, |Real.sigmoid (-(B * w k)) * G k i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase j, Real.exp (-(B * f * δ / 4)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
        simpa using mul_le_mul (hghost k (Finset.ne_of_mem_erase hk)) (hG.bound i k)
          (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _

end LongTails.Proofs.SeparableLogisticRingFiring
