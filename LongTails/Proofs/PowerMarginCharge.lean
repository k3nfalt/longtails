import LongTails.Proofs.PowerMarginCarrier

open Real Finset
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginCharge

open PowerMarginHash PowerMarginMesh PowerMarginCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

lemma cost (a b r s : ι → ℝ) (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) :
    ∑ i, ∑ j, (a i * b j) * (2*(r i + s j)) =
      2*((∑ i, a i * r i) + ∑ j, b j * s j) := by
  have ht (i j : ι) : (a i * b j) * (2*(r i + s j)) =
      (2*(a i*r i))*b j + a i*(2*(b j*s j)) := by ring
  simp_rw [ht,sum_add_distrib,← mul_sum, hb, mul_one, ← sum_mul, ha, one_mul]
  rw [← mul_sum, mul_add]

lemma center (a b : ι → ℝ) (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) (x y : ι → E) :
    ∑ i, ∑ j, (a i * b j) • (x i - y j) =
      (∑ i, a i • x i) - ∑ j, b j • y j := by
  have ht (i j : ι) : (a i * b j) • (x i - y j) =
      b j • a i • x i - a i • b j • y j := by
    rw [smul_sub,smul_smul,smul_smul,mul_comm (b j)]
  simp_rw [ht,sum_sub_distrib,← sum_smul,hb,one_smul,← smul_sum,← sum_smul,ha,one_smul]

lemma biased (P : E →ₗ[ℝ] E) (a b r s : ι → ℝ) (x y : ι → E) (D : ι → ι → E)
    (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1)
    (han : ∀ i, 0 ≤ a i) (hbn : ∀ i, 0 ≤ b i)
    (he : ∀ i j, a i ≠ 0 → b j ≠ 0 → ‖P (D i j - (x i - y j))‖ ≤ 2*(r i+s j)) :
    ‖P ((∑ i, ∑ j, (a i*b j) • D i j) -
      ((∑ i, a i • x i) - ∑ j, b j • y j))‖ ≤
      2*((∑ i, a i * r i) + ∑ j, b j * s j) := by
  rw [← cost a b r s ha hb,← center a b ha hb]
  simp only [← sum_sub_distrib, ← smul_sub,map_sum,map_smul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  by_cases hi : a i = 0
  · simp [hi]
  by_cases hj : b j = 0
  · simp [hj]
  have h := mul_nonneg (han i) (hbn j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (he i j hi hj) h

variable {d m n b : ℕ} [NeZero b] {h : ℝ}

noncomputable def avg (m n : ℕ) (p : Path b d E) (h : ℝ) (j : Fin b) :=
  ∑ i : Label m d n, weight h (p.z j) i ^ 2 • p.x (first h p.z i)

noncomputable def estimate (m n : ℕ) (p : Path b d E) (h : ℝ) (j : Fin b) :=
  ∑ i : Label m d n, ∑ k : Label m d n,
    (weight h (p.z j) i ^ 2 * weight (2*h) (p.z j) k ^ 2) • charge p h i k

lemma estimate_error (p : Path b d E) (hh : 0 < h) (hn : √d < (n:ℝ)*h) (m : ℕ) (j : Fin b) :
    ‖p.P j (estimate m n p h j - (avg m n p h j - avg m n p (2*h) j))‖ ≤
      4*(b:ℝ)^2 * (4/5:ℝ)^m := by
  have hh' : 0 < 2*h := by positivity
  have hn' : √d < (n:ℝ)*(2*h) := by nlinarith
  refine (biased (p.P j) _ _ (fun i : Label m d n => risk h p.z i.1)
    (fun i : Label m d n => risk (2*h) p.z i.1)
    (fun i => p.x (first h p.z i)) (fun i => p.x (first (2*h) p.z i))
    (charge p h) (total hh hn (p.z_small j) m) (total hh' hn' (p.z_small j) m)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_).trans ?_
  · intro u v hu hv
    exact missed hh u v j (fun e => hu (by simp [e])) (fun e => hv (by simp [e]))
  rw [weight_sketch hh hn (p.z_small j) (risk h p.z),
      weight_sketch hh' hn' (p.z_small j) (risk (2*h) p.z)]
  linarith only [risk_bound hh p.z m,risk_bound hh' p.z m]

lemma avg_error (p : Path b d E) (hh : 0 < h) (hn : √d < (n:ℝ)*h) {L : ℝ}
    (hL : 0 ≤ L) (hs : Stable p L) (m : ℕ) (j : Fin b) :
    ‖p.P j (avg m n p h j - p.x j)‖ ≤ L*(4*h)+2*(b:ℝ)^2*(4/5:ℝ)^m := by
  have ht := total hh hn (p.z_small j) m
  have hu : p.x j = ∑ i : Label m d n, weight h (p.z j) i ^ 2 • p.x j := by
    rw [← sum_smul,ht,one_smul]
  unfold avg
  rw [hu,← sum_sub_distrib]
  simp only [← smul_sub,map_sum,map_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Label m d n, weight h (p.z j) i ^ 2 * (L*(4*h)+2*risk h p.z i.1) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : weight h (p.z j) i = 0
      · simp [hi]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      obtain ⟨ha,hb⟩ := reached p.z i j hi
      let a := first h p.z i
      have he := hs a j
      rw [max_eq_right hb] at he
      by_cases hc : 4*h ≤ ‖p.z a-p.z j‖
      · have hg := (p.short j (p.x a - p.x j)).trans (norm_sub_le _ _)
        exact hg.trans (by linarith only [p.x_small a,p.x_small j,hits hh ha hi hc,
          show 0 ≤ L*(4*h) by positivity])
      exact he.trans (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (le_of_not_ge hc) hL)
        (mul_nonneg (by norm_num) (risk_nonneg _ _ _)))
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib,← sum_mul, ht,one_mul,
        mul_left_comm (weight _ _ _ ^ 2) 2, ← mul_sum]
      rw [weight_sketch hh hn (p.z_small j) (risk h p.z)]
      linarith only [risk_bound hh p.z m]

noncomputable def stack (m n : ℕ) (p : Path b d E) (h : ℝ) (j : Fin b) (l : ℕ) :=
  avg m n p (2^l*h) j + ∑ t ∈ range l, estimate m n p (2^t*h) j

lemma stack_error (p : Path b d E) (hh : 0 < h) (hn : √d < (n:ℝ)*h) {L : ℝ}
    (hL : 0 ≤ L) (hs : Stable p L) (m : ℕ) (j : Fin b) (l : ℕ) :
    ‖p.P j (stack m n p h j l - p.x j)‖ ≤
      L*(4*h)+(4*l+2)*(b:ℝ)^2*(4/5:ℝ)^m := by
  induction l with
  | zero => simpa [stack] using avg_error p hh hn hL hs m j
  | succ l ih =>
    have he : √d < (n:ℝ)*(2^l*h) := hn.trans_le (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))) (by positivity))
    have hg := estimate_error p (by positivity) he m j
    have hi : stack m n p h j (l+1) - p.x j =
        (stack m n p h j l - p.x j) +
        (estimate m n p (2^l*h) j - (avg m n p (2^l*h) j - avg m n p (2*(2^l*h)) j)) := by
      simp only [stack,sum_range_succ,pow_succ', mul_assoc]
      abel
    rw [hi,map_add]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith only [ih,hg]

end LongTails.Proofs.PowerMarginCharge
