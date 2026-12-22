import LongTails.Proofs.BarrierSaddleProfiles

namespace LongTails.Proofs.BarrierSaddleBounds

open BarrierSaddleProfiles BarrierSaddleSwitch

lemma segment {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) {a b M : ℝ}
    (hab : a ≤ b) (hg : ∀ x, a ≤ x → x ≤ b → |g x| ≤ M) : |f b - f a| ≤ M * (b - a) := by
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
    (a := a) (b := b) (C := M) (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hg x hx.1 hx.2.le) b ⟨hab, le_rfl⟩

lemma bounded {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) {M : ℝ} (hm : 0 ≤ M)
    (h₁ : ∀ x, |g x| ≤ M) (h₂ : ∀ x, 6 ≤ |x| → g x = 0) (t : ℝ) :
    |f t - f 0| ≤ 6 * M := by
  have hbase (u : ℝ) (hu : |u| ≤ 6) : |f u - f 0| ≤ 6 * M := by
    rw [abs_le] at hu
    rcases le_total 0 u with hz | hz
    · exact (segment h hz (fun x _ _ => h₁ x)).trans (by nlinarith)
    · rw [abs_sub_comm]
      exact (segment h hz (fun x _ _ => h₁ x)).trans (by nlinarith)
  by_cases ht : |t| ≤ 6
  · exact hbase t ht
  rcases le_abs.mp (le_of_not_ge ht) with hpos | hneg
  · have he := segment h (M := 0) hpos (fun x hx _ => by
      rw [h₂ x (hx.trans (le_abs_self x)), abs_zero])
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at he
    rw [he]
    exact hbase _ (by norm_num)
  · have he := segment h (M := 0) (show t ≤ -6 by linarith) (fun x _ hx => by
      rw [h₂ x (by linarith [neg_le_abs x]), abs_zero])
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at he
    rw [← he]
    exact hbase _ (by norm_num)

lemma vanishing {t : ℝ} (ht : 6 ≤ |t|) :
    B₁ t = 0 ∧ B₂ t = 0 ∧ B₃ t = 0 ∧ P₁ t = 0 ∧ P₂ t = 0 ∧ P₃ t = 0 := by
  have aux (u : ℝ) (hu : 6 ≤ u) :
      B₁ u = 0 ∧ B₂ u = 0 ∧ B₃ u = 0 ∧ P₁ u = 0 ∧ P₂ u = 0 ∧ P₃ u = 0 := by
    obtain ⟨i,j,k,l,m,n⟩ := nonneg_form (show 0 ≤ u by linarith)
    obtain ⟨a,c,d⟩ := b_full (show 11 / 2 ≤ u by linarith)
    obtain ⟨e,f,g,_⟩ := full (show 3 + 1 / 2 ≤ u by linarith)
    simp [i,j,k,l,m,n,a,c,d,e,f,g]
  rcases le_abs.mp ht with h | h
  · exact aux t h
  · obtain ⟨i,j,k,l,m,n,_⟩ := parity t
    simpa only [i,j,k,l,m,n,neg_eq_zero] using aux (-t) h

private lemma product_abs {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

set_option maxHeartbeats 800000 in
lemma jets_pos {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 6) :
    |B₁ t| ≤ 32 ∧ |B₂ t| ≤ 2 ^ 32 ∧ |B₃ t| ≤ 2 ^ 32 ∧
    |P₁ t| ≤ 24 ∧ |P₂ t| ≤ 2 ^ 32 ∧ |P₃ t| ≤ 2 ^ 32 := by
  obtain ⟨i,j,k,l,m,n⟩ := nonneg_form ht
  rw [i,j,k,l,m,n]
  obtain ⟨a₁,a₂⟩ := range 1 t
  obtain ⟨c₁,c₂⟩ := range 3 t
  obtain ⟨e₁,e₂⟩ := range 5 t
  have aux (a : ℝ) : |r₁ a t| ≤ 2 ^ 24 := (abs_of_nonneg (jets a t).1).trans_le (jets a t).2.1
  have hx : |t - 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |t - 3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |t| ≤ 6 := (abs_of_nonneg ht).trans_le hu
  unfold b b₁ b₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp (product_abs hx ((abs_of_nonneg a₁).trans_le a₂))).1,
      (abs_le.mp (product_abs hx ((abs_of_nonneg a₁).trans_le a₂))).2,
      (abs_le.mp (product_abs hy ((abs_of_nonneg c₁).trans_le c₂))).1,
      (abs_le.mp (product_abs hy ((abs_of_nonneg c₁).trans_le c₂))).2]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (product_abs hx (aux 1)), abs_le.mp (product_abs hy (aux 3)),
      abs_le.mp (aux 5)]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (product_abs hx (jets 1 t).2.2.1),
      abs_le.mp (product_abs hy (jets 3 t).2.2.1), abs_le.mp (jets 5 t).2.2.1,
      abs_le.mp (aux 1), abs_le.mp (aux 3)]
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (product_abs hz (aux 3))]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (product_abs hz (jets 3 t).2.2.1), abs_le.mp (aux 3)]

lemma bounds (t : ℝ) :
    |B₁ t| ≤ 32 ∧ |B₂ t| ≤ 2 ^ 32 ∧ |B₃ t| ≤ 2 ^ 32 ∧
    |P₁ t| ≤ 24 ∧ |P₂ t| ≤ 2 ^ 32 ∧ |P₃ t| ≤ 2 ^ 32 := by
  rcases le_total 6 |t| with ht | ht
  · obtain ⟨i,j,k,l,m,n⟩ := vanishing ht
    norm_num [i,j,k,l,m,n]
  have h := jets_pos (abs_nonneg t) ht
  rcases le_total 0 t with h₀ | h₀
  · rwa [abs_of_nonneg h₀] at h
  · obtain ⟨i,j,k,l,m,n,_⟩ := parity t
    simpa only [abs_of_nonpos h₀, i,j,k,l,m,n,abs_neg] using h

lemma values (t : ℝ) : |B t| ≤ 192 ∧ 0 ≤ P t ∧ |P t| ≤ 400 := by
  have hb := bounded dB (M := 32) (by norm_num) (fun x => (bounds x).1)
    (fun _ h => (vanishing h).1) t
  have hp := bounded dP (M := 24) (by norm_num) (fun x => (bounds x).2.2.2.1)
    (fun _ h => (vanishing h).2.2.2.1) t
  rw [show B 0 = 0 by simp [B], sub_zero] at hb
  rw [show P 0 = 256 by simp [P], abs_le] at hp
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma near {t : ℝ} (ht : |t| ≤ 1) : B t = 0 := by
  have hh (x : ℝ) (hx : -1 ≤ x) (hy : x ≤ 1) : |B₁ x| ≤ 0 := by
    rw [B₁, (b_flat hy).1, (b_flat (by linarith : -x ≤ 1)).1, sub_zero, abs_zero]
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  have h0 : B 0 = 0 := by simp [B]
  rcases le_total 0 t with h | h
  · simpa [h0] using segment dB h (M := 0) (fun x hx hy => hh x (by linarith) (by linarith))
  · simpa [h0] using segment dB h (M := 0) (fun x hx hy => hh x (by linarith) (by linarith))

end LongTails.Proofs.BarrierSaddleBounds
