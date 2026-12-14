import LongTails.Proofs.LogisticNeighborRecursion
import LongTails.Proofs.SeparableLogisticFiring

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open Real

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def kick (a x : E) := sigmoid (-⟪x,a⟫) • a

private def residual (C : Chain d) (i : Site d) (β : ℝ) (A : Site d → E) (b : E) : E :=
  (∑ j ∈ Finset.univ.erase i, (C.h*C.μ j) • A j) + (C.h*β) • b

private def quietRate (h : ℝ) : ℝ := exp (-(16*log h)) * (1+(h^2+1)*1)

private lemma quiet_small (C : Chain d) : 2*C.h*quietRate C.h ≤ 1/C.h^10 := by
  have hp := C.h_pos
  have sq : 1 ≤ C.h^2 := one_le_pow₀ (by linarith only [C.h_min])
  have top : C.h^2 * C.h ≤ C.h^5 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith only [C.h_min]) (by decide)
  unfold quietRate
  rw [exp_neg,show 16 * log C.h = log (C.h^16) by rw [log_pow]; norm_num,exp_log (by positivity)]
  field_simp
  nlinarith only [sq,top,mul_le_mul_of_nonneg_right C.h_min (sq_nonneg C.h)]

private lemma mass_small (C : Chain d) (P : Path C) : (P.J:ℝ) * (1/C.h^10) ≤ 1/16 := by
  have hp := C.h_pos
  have top : C.h^2 * C.h ≤ C.h^10 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith only [C.h_min]) (by decide)
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [P.length,top,mul_le_mul_of_nonneg_right C.h_min (sq_nonneg C.h),sq_nonneg C.h]

private lemma residual_sub (C : Chain d) (i : Site d) (β : ℝ) (A A' : Site d → E) (b b' : E) :
    residual C i β A b - residual C i β A' b' =
      residual C i β (fun j => A j - A' j) (b-b') := by
  simp only [residual,smul_sub,Finset.sum_sub_distrib,add_sub_add_comm]

private lemma residual_le (C : Chain d) (i : Site d) {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1)
    {A : Site d → E} {b : E} {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ j, j ≠ i → ‖A j‖ ≤ quietRate C.h * D) (hbq : ‖b‖ ≤ quietRate C.h * D) :
    ‖residual C i β A b‖ ≤ 1/C.h^10 * D := by
  have hp := C.h_pos
  have hq : 0 ≤ quietRate C.h * D := (norm_nonneg _).trans hbq
  have sum : ∑ j ∈ Finset.univ.erase i, C.μ j ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      (fun j _ _ => (C.mu_pos j).le)).trans (C.total.trans (by norm_num))
  have h₁ : ‖∑ j ∈ Finset.univ.erase i, (C.h*C.μ j) • A j‖ ≤ C.h * (quietRate C.h * D) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, C.h*C.μ j*(quietRate C.h * D) := by
        apply Finset.sum_le_sum
        intro j hj
        have mul := mul_pos hp (C.mu_pos j)
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos mul]
        exact mul_le_mul_of_nonneg_left (hA j (Finset.mem_erase.mp hj).1) mul.le
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le sum) hq
  have h₂ : ‖(C.h*β) • b‖ ≤ C.h * (quietRate C.h * D) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le hb)]
    exact mul_le_mul (mul_le_of_le_one_right hp.le hb') hbq (norm_nonneg _) hp.le
  unfold residual
  apply (norm_add_le ..).trans
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (quiet_small C) hD]

private lemma kick_small (C : Chain d) (a x : E) (ha : ‖a‖ ≤ 1)
    (hx : 16*log C.h ≤ ⟪x,a⟫) : ‖kick a x‖ ≤ quietRate C.h * 1 := by
  rw [kick,norm_smul,Real.norm_eq_abs,abs_of_pos (sigmoid_pos _),mul_one]
  apply (mul_le_of_le_one_right (sigmoid_nonneg _) ha).trans
  apply ((SeparableLogisticFiring.sigmoid_neg_le_exp _).trans (exp_le_exp.mpr (neg_le_neg hx))).trans
  exact le_mul_of_one_le_right (exp_pos _).le (by nlinarith only [sq_nonneg C.h])

private lemma kick_close (C : Chain d) (a b x y : E) (ha : ‖a‖ ≤ 1)
    (hy : ‖y‖ ≤ C.h^2) (hx : 16*log C.h ≤ ⟪x,a⟫) (hz : 16*log C.h ≤ ⟪y,b⟫)
    (D : ℝ) (da : ‖a-b‖ ≤ D) (dx : ‖x-y‖ ≤ D) :
    ‖kick a x - kick b y‖ ≤ quietRate C.h * D := by
  let r := exp (-(16*log C.h))
  have tiny (t : ℝ) (ht : t ≤ -(16*log C.h)) : sigmoid t ≤ r := by
    have h := SeparableLogisticFiring.sigmoid_neg_le_exp (-t)
    rw [neg_neg] at h
    exact h.trans (exp_le_exp.mpr ht)
  have diff : |-⟪x,a⟫ - (-⟪y,b⟫)| ≤ D + C.h^2*D := by
    rw [show -⟪x,a⟫ - (-⟪y,b⟫) = -(⟪x-y,a⟫ + ⟪y,a-b⟫) by
      rw [inner_sub_left,inner_sub_right]; ring,abs_neg]
    exact (abs_add_le ..).trans (add_le_add ((abs_real_inner_le_norm ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ha).trans dx))
      ((abs_real_inner_le_norm ..).trans (mul_le_mul hy da (norm_nonneg _) (sq_nonneg _))))
  have coef : |sigmoid (-⟪x,a⟫) - sigmoid (-⟪y,b⟫)| ≤ r*(D+C.h^2*D) := by
    obtain ⟨t,_,ht,eq⟩ := SeparableLogisticSecants.secant (-⟪x,a⟫) (-⟪y,b⟫)
    rw [eq,abs_mul,abs_of_pos (SeparableLogisticSecants.positive _)]
    have hs : SeparableLogisticSecants.slope t ≤ sigmoid t :=
      mul_le_of_le_one_right (sigmoid_nonneg _) (by linarith only [sigmoid_nonneg t])
    exact mul_le_mul (hs.trans (tiny _ (ht.trans (max_le (neg_le_neg hx) (neg_le_neg hz)))))
      diff (abs_nonneg _) (exp_pos _).le
  unfold kick
  apply (norm_sub_le_norm_sub_add_norm_sub _ (sigmoid (-⟪y,b⟫) • a) _).trans
  rw [← sub_smul, ← smul_sub, norm_smul, norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sigmoid_pos _)]
  apply (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ha).trans coef)
    (mul_le_mul (tiny _ (neg_le_neg hz)) da (norm_nonneg _) (exp_pos _).le)).trans_eq
  unfold quietRate r
  ring

private lemma selected (C : Chain d) {i : Site d} {r : ℝ} {f f' : Site d → ℝ}
    (M : Move C i r f f') (y : ℝ) (hy : |y-f' i| ≤ 1/8) :
    C.B/(100*C.h) ≤ C.μ i * sigmoid (-y) := by
  have hlog := (SeparableLogisticSecants.log_change (-y) (-(f' i))).2
  rw [show -y - -(f' i) = -(y - f' i) by ring,abs_neg] at hlog
  have h₁ := (SeparableLogisticSecants.relative (sigmoid_pos _) (sigmoid_pos _)
    (hlog.trans hy)).1
  have h₂ : 1/2 * sigmoid (-(f' i)) ≤ sigmoid (-y) := by
    apply le_trans _ h₁
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-(1/8:ℝ))])
      (sigmoid_nonneg _)
  have h₃ : C.h*C.μ i*sigmoid (-(f' i)) = C.c*r := by
    rw [M.coeff,← mul_assoc,mul_div_cancel₀ _ C.c_pos.ne']
  have h₄ := mul_le_mul C.c_min M.lower (div_nonneg C.b_pos.le (by norm_num)) C.c_pos.le
  rw [div_le_iff₀ (mul_pos (by norm_num) C.h_pos)]
  linarith only [h₃,h₄,C.b_pos,mul_le_mul_of_nonneg_left h₂ (mul_pos C.h_pos (C.mu_pos i)).le]

private lemma reassemble (C : Chain d) (i : Site d) (v : Site d → E) (shift : E) (β : ℝ)
    (helper : E → E) (y z w : E) (hshift : ⟪shift,v i⟫ = 0)
    (h : single C i (v i) y + residual C i β (fun j => kick (v j) (y+shift))
      (kick (helper z) (y+shift)) = w) :
    y + shift + (∑ j, (C.h*C.μ j*sigmoid (-⟪y+shift,v j⟫)) • v j) +
      (C.h*β*sigmoid (-⟪y+shift,helper z⟫)) • helper z = w + shift := by
  rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [single,residual,kick,smul_smul]
  rw [inner_add_left y shift (v i),hshift,add_zero]
  abel

lemma correct {d : ℕ} (C : Chain d) (P : Path C)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : Site d → E) (χ : ℕ → E) (shift : E) (β : ℝ) (helper : E → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hd : ∀ i, ⟪v i,v i⟫ = C.a i / C.c)
    (hshift : ∀ i, ⟪shift,v i⟫ = 0)
    (hs : ∀ t, t ≤ P.J → ∀ i, ⟪χ t,v i⟫ = P.f t i)
    (hu : ∀ t, t < P.J → χ (t+1) + (C.c * P.q t) • v (P.i t) = χ t)
    (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hn : ∀ t, t ≤ P.J → ‖χ t + shift‖ ≤ C.h^2/2)
    (hh : ∀ z, ‖z - χ P.J‖ ≤ 1/8 → ‖helper z‖ ≤ 1)
    (hl : ∀ z w, ‖helper z - helper w‖ ≤ 4/C.h * ‖z-w‖)
    (hq : ∀ t, t ≤ P.J → ∀ y z, ‖y - χ t‖ ≤ 1/8 → ‖z - χ P.J‖ ≤ 1/8 →
      C.h/16 ≤ ⟪y + shift, helper z⟫) :
    ∃ y : ℕ → E, (∀ t, t ≤ P.J → ‖y t - χ t‖ ≤ 1/8) ∧
      (∀ t, t < P.J →
        let x := y (t+1) + shift
        x + (∑ i, (C.h*C.μ i*Real.sigmoid (-⟪x,v i⟫)) • v i) +
          (C.h*β*Real.sigmoid (-⟪x,helper (y P.J)⟫)) • helper (y P.J) = y t + shift) ∧
      (∀ t, t < P.J → C.B/(100*C.h) ≤
        C.μ (P.i t) * Real.sigmoid (-⟪y (t+1) + shift,v (P.i t)⟫)) := by
  let F (t : ℕ) := single C (P.i t) (v (P.i t))
  let G (t : ℕ) := undo C (P.i t) (v (P.i t))
  let e (t : ℕ) (y z : E) := residual C (P.i t) β (fun j => kick (v j) (y+shift))
    (kick (helper z) (y+shift))
  have inv (t : ℕ) (ht : t < P.J) :=
    inverse_at_move C _ (P.step t ht) (hv _) (hd _) (hs t ht.le _) (hs (t+1) ht _) (hu t ht)
  have close (t : ℕ) (ht : t < P.J) (y : E) (hy : ‖y-χ (t+1)‖ ≤ 1/8) (j : Site d) :
      |⟪y+shift,v j⟫-P.f (t+1) j| ≤ 1/8 := by
    rw [inner_add_left,hshift,add_zero,← hs _ ht j]
    exact (score_close (hv _)).trans hy
  have off (t : ℕ) (ht : t < P.J) (y : E) (hy : ‖y-χ (t+1)‖ ≤ 1/8)
      (j : Site d) (hj : j ≠ P.i t) : 16*log C.h ≤ ⟪y+shift,v j⟫ := by
    linarith only [C.log_min,C.b_min,(P.step t ht).quiet j hj,(abs_le.mp (close t ht y hy j)).1]
  have aux (t : ℕ) (ht : t < P.J) (y z : E) (hy : ‖y-χ (t+1)‖ ≤ 1/8)
      (hz : ‖z-χ P.J‖ ≤ 1/8) : 16*log C.h ≤ ⟪y+shift,helper z⟫ := by
    linarith only [C.h_pos,C.b_min,C.b_small,C.d_eq,hq (t+1) ht y z hy hz]
  have small (t : ℕ) (ht : t < P.J) (y z : E) (hy : ‖y-χ (t+1)‖ ≤ 1/8)
      (hz : ‖z-χ P.J‖ ≤ 1/8) : ‖e t y z‖ ≤ 1/C.h^10 := by
    apply le_trans _ (mul_one (1/C.h^10)).le
    exact residual_le C _ hb hb' zero_le_one
      (fun j hj => kick_small C _ _ (hv j) (off t ht y hy j hj))
      (kick_small C _ _ (hh z hz) (aux t ht y z hy hz))
  have lip (t : ℕ) (ht : t < P.J) (y z y' z' : E)
      (hy : ‖y-χ (t+1)‖ ≤ 1/8) (hz : ‖z-χ P.J‖ ≤ 1/8)
      (hy' : ‖y'-χ (t+1)‖ ≤ 1/8) (hz' : ‖z'-χ P.J‖ ≤ 1/8)
      (D : ℝ) (dy : ‖y-y'‖ ≤ D) (dz : ‖z-z'‖ ≤ D) :
      ‖e t y z-e t y' z'‖ ≤ 1/C.h^10 * D := by
    have hD := (norm_nonneg _).trans dz
    have hs' : ‖y'+shift‖ ≤ C.h^2 := by
      have h := norm_sub_norm_le (y'+shift) (χ (t+1)+shift)
      rw [add_sub_add_right_eq_sub] at h
      nlinarith only [h,hy',hn (t+1) ht,C.h_min,sq_nonneg (C.h-1)]
    have hdy : ‖(y+shift)-(y'+shift)‖ ≤ D := by rwa [add_sub_add_right_eq_sub]
    have hdz : ‖helper z-helper z'‖ ≤ D :=
      (hl z z').trans ((mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one C.h_pos).mpr (by linarith only [C.h_min]))).trans dz)
    unfold e
    rw [residual_sub]
    exact residual_le C _ hb hb' hD (fun j hj =>
      kick_close C _ _ _ _ (hv j) hs' (off t ht y hy j hj) (off t ht y' hy' j hj) D
        (by simpa using hD) hdy)
      (kick_close C _ _ _ _ (hh z hz) hs' (aux t ht y z hy hz) (aux t ht y' z' hy' hz') D hdz hdy)
  obtain ⟨y,near,eq⟩ := solve P.J χ F G e (1/C.h^10) (by have := C.h_pos; positivity)
    (mass_small C P) inv small lip
  refine ⟨y,near,?_,?_⟩
  · intro t ht
    exact reassemble C (P.i t) v shift β helper (y (t+1)) (y P.J) (y t) (hshift _) (eq t ht)
  · intro t ht
    exact selected C (P.step t ht) _ (close t ht _ (near _ ht) _)

end LongTails.Proofs.LogisticNeighbor
