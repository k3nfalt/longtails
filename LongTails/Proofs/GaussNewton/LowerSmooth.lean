import LongTails.Proofs.GaussNewton.LowerChain

noncomputable section
namespace GaussNewton.Lower
open Finset
open scoped Gradient

lemma product_diff {a b c d A B : ℝ} (h₁ : |b| ≤ B) (h₂ : |c| ≤ A) :
    |a*b-c*d| ≤ B*|a-c| + A*|b-d| := by
  rw [show a*b-c*d = b*(a-c) + c*(b-d) by ring]
  exact (abs_add_le ..).trans (by
    rw [abs_mul, abs_mul]
    gcongr)

lemma gateSlope_left {t : ℝ} (ht : t ≤ 0) : gateSlope t = 0 := by
  unfold gateSlope
  grind [abs_of_nonpos]

lemma B_pos {u : ℝ} (hu : 0 ≤ u) (v : ℝ) : B u v = gateSlope u * ramp v := by
  simp [B, gateSlope_left (neg_nonpos.mpr hu)]

lemma B_neg (u v : ℝ) : B (-u) (-v) = B u v := by simp [B, add_comm]

lemma B_lip_first_pos {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (v : ℝ) :
    |B u v-B w v| ≤ 12*|u-w| := by
  rw [B_pos hu, B_pos hw, ← sub_mul, abs_mul, abs_of_nonneg (ramp_bounds v).1]
  calc
    _ ≤ (4*|u-w|)*3 := mul_le_mul (gateSlope_lip _ _) (ramp_bounds v).2
      (ramp_bounds v).1 (by positivity)
    _ = _ := by ring

lemma B_lip_first (u w v : ℝ) : |B u v-B w v| ≤ 12*|u-w| := by
  have hn (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) :
      |B a v - B b v| ≤ 12*|a-b| := by
    simpa only [B_neg, neg_sub_neg, abs_sub_comm b a] using
      B_lip_first_pos (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (-v)
  have cross (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) :
      |B a v - B b v| ≤ 12*|a-b| := by
    have h₁ := B_lip_first_pos ha (le_refl 0) v
    have h₂ := hn 0 b le_rfl hb
    have h₃ := abs_sub_le (B a v) (B 0 v) (B b v)
    rw [sub_zero, abs_of_nonneg ha] at h₁
    rw [zero_sub, abs_neg, abs_of_nonpos hb] at h₂
    rw [abs_of_nonneg (by linarith : 0 ≤ a-b)]
    linarith
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 w with hw | hw
  · exact B_lip_first_pos hu hw v
  · exact cross u w hu hw
  · simpa only [abs_sub_comm (B w v) (B u v), abs_sub_comm w u] using cross w u hw hu
  · exact hn u w hu hw

lemma B_lip_second (u v z : ℝ) : |B u v - B u z| ≤ 2*|v-z| := by
  have hp (a b c : ℝ) (ha : 0 ≤ a) : |B a b-B a c| ≤ 2*|b-c| := by
    rw [B_pos ha, B_pos ha, ← mul_sub, abs_mul, abs_of_nonneg (gateSlope_bounds _).1]
    exact mul_le_mul ((gateSlope_bounds _).2.trans (min_le_left _ _)) (ramp_lip _ _)
      (abs_nonneg _) (by norm_num)
  rcases le_total 0 u with h | h
  · exact hp _ _ _ h
  · simpa only [B_neg, neg_sub_neg, abs_sub_comm z v] using hp (-u) (-v) (-z) (neg_nonneg.mpr h)

lemma B_lip (u v w z : ℝ) : |B u v - B w z| ≤ 12*|u-w| + 2*|v-z| :=
  (abs_sub_le _ (B w v) _).trans (add_le_add (B_lip_first u w v) (B_lip_second w v z))

lemma D_lip (u v w z : ℝ) : |D u v - D w z| ≤ 2*|u-w| + |v-z| := by
  have h := product_diff (a := gate |u|) (b := rampSlope v) (c := gate |w|) (d := rampSlope z)
    (by simpa [abs_of_nonneg (rampSlope_bounds _).1] using (rampSlope_bounds v).2)
    (by simpa [abs_of_nonneg (gate_bounds _).1] using (gate_bounds |w|).2)
  simp only [one_mul] at h
  exact h.trans (add_le_add ((gate_lip ..).trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u w) (by norm_num)))
    (rampSlope_lip ..))

def δ {n : ℕ} (x y : V n) (i : ℕ) := |coord x i - coord y i|

lemma chain_row_bound {n : ℕ} (T : ℕ) (x y : V n) (j : Fin n) :
    |(∇ (chain T) x) j - (∇ (chain T) y) j| ≤
      2*δ x y j.val + 13*δ x y (j.val+1) + 2*δ x y (j.val+2) := by
  rw [chain_gradient, chain_gradient]
  have ha := D_lip (coord x j.val) (coord x (j.val+1)) (coord y j.val) (coord y (j.val+1))
  have hb := B_lip (coord x (j.val+1)) (coord x (j.val+2))
    (coord y (j.val+1)) (coord y (j.val+2))
  unfold δ
  split_ifs <;> grind [abs_le, abs_nonneg, le_abs_self, neg_le_abs]

lemma norm_sq_deltas {n : ℕ} (x y : V n) :
    ∑ i ∈ range n, (δ x y (i+1))^2 = ‖x-y‖^2 := by
  rw [← Fin.sum_univ_eq_sum_range, EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro i _
  simp [δ, coord, i.isLt, PiLp.sub_apply]

lemma tridiagonal_estimate {n : ℕ} (g x y : V n)
    (h : ∀ j : Fin n, |g j| ≤ 2*δ x y j.val + 13*δ x y (j.val+1) + 2*δ x y (j.val+2)) :
    ‖g‖ ≤ 17*‖x-y‖ := by
  let d := δ x y
  have hd (i : ℕ) : 0 ≤ d i := abs_nonneg _
  have he0 : d 0 = 0 := by simp [d, δ, coord]
  have hen : d (n+1) = 0 := by simp [d, δ, coord]
  have hl : (∑ i ∈ range n, (d i)^2) ≤ ∑ i ∈ range n, (d (i+1))^2 := by
    have he := Finset.sum_range_succ' (fun i ↦ (d i)^2) n
    rw [Finset.sum_range_succ, he0] at he
    nlinarith [sq_nonneg (d n)]
  have hr : (∑ i ∈ range n, (d (i+2))^2) ≤ ∑ i ∈ range n, (d (i+1))^2 := by
    have he := Finset.sum_range_succ' (fun i ↦ (d (i+1))^2) n
    rw [Finset.sum_range_succ, hen] at he
    nlinarith [sq_nonneg (d 1)]
  have hj (j : Fin n) : (g j)^2 ≤
      17*(2*(d j.val)^2 + 13*(d (j.val+1))^2 + 2*(d (j.val+2))^2) := by
    have hj' := sq_le_sq' (a := g j)
      ((abs_le.mp (h j)).1) ((abs_le.mp (h j)).2)
    nlinarith [sq_nonneg (d j.val-d (j.val+1)), sq_nonneg (d j.val-d (j.val+2)),
      sq_nonneg (d (j.val+1)-d (j.val+2))]
  have he := sum_le_sum (s := univ) fun j _ ↦ hj j
  rw [← EuclideanSpace.real_norm_sq_eq] at he
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at he
  have hs (a : ℕ) : (∑ j : Fin n, d (j.val+a)^2) = ∑ i ∈ range n, d (i+a)^2 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ d (i+a)^2) n
  have hs0 : (∑ j : Fin n, d j.val ^ 2) = ∑ i ∈ range n, d i ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ d i ^ 2) n
  rw [hs0, hs 1, hs 2] at he
  have hm := norm_sq_deltas x y
  change (∑ i ∈ range n, d (i+1)^2) = _ at hm
  nlinarith [norm_nonneg g, norm_nonneg (x-y)]

theorem chain_lipschitz {n : ℕ} (T : ℕ) (x y : V n) :
    ‖∇ (chain T) x - ∇ (chain T) y‖ ≤ 17*‖x-y‖ :=
  tridiagonal_estimate _ x y fun j ↦ chain_row_bound T x y j

end GaussNewton.Lower
