import LongTails.Proofs.LogisticNeighborExpansion
import LongTails.Proofs.LogisticNeighborFront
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
    (M : Move C i r f' f) (y : ℝ) (hy : |y-f' i| ≤ 1/8) :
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

private lemma reassemble (C : Chain d) (i : Site d) (v : Site d → E) (β : ℝ)
    (helper : E → E) (y z w : E)
    (h : single C i (v i) y + residual C i β (fun j => kick (v j) y)
      (kick (helper z) y) = w) :
    y + (∑ j, (C.h*C.μ j*sigmoid (-⟪y,v j⟫)) • v j) +
      (C.h*β*sigmoid (-⟪y,helper z⟫)) • helper z = w := by
  rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [single,residual,kick,smul_smul]
  abel

open SeparableLogisticIncidence

abbrev State (d : ℕ) := Space (Site d)

def gd (C : Chain d) (β : ℝ) (z x : State d) :=
  x + (∑ i, (C.h*C.μ i*sigmoid (-⟪x,v C i⟫)) • v C i) +
    (C.h*β*sigmoid (-⟪x,helper C β z⟫)) • helper C β z

def miss (C : Chain d) (x : State d) :=
  ∃ i, C.B/(100*C.h) ≤ C.μ i * sigmoid (-⟪x,v C i⟫)

lemma propagate {C : Chain d} {i : Site d} {q β : ℝ} {f g : Site d → ℝ}
    (P : Front C f) (M : Move C i q f g) (pos : ∀ i, 0 < f i)
    (bound : C.potential f ≤ 2*C.D) (hb : 19/20 ≤ β) (hb' : β ≤ 1)
    (x z : State d) (hx : ‖x-P.point‖ ≤ 1/8) (hz : ‖z-P.origin‖ ≤ 1/8) :
    miss C x ∧
    ‖x-P.point‖ ≤ ‖gd C β z x-(P.point+(C.c*q) • v C i)‖ + 1/C.h^10 ∧
    (x = P.point → ‖gd C β z x-(P.point+(C.c*q) • v C i)‖ ≤ 1/C.h^10) ∧
    ∀ y w, ‖y-P.point‖ ≤ 1/8 → ‖w-P.origin‖ ≤ 1/8 → ‖z-w‖ ≤ 2*‖x-y‖ →
      (1-1/C.h^10)*‖x-y‖ ≤ ‖gd C β z x-gd C β w y‖ := by
  let G := single C i (v C i)
  let e (x z : State d) := residual C i β (fun j => kick (v C j) x) (kick (helper C β z) x)
  have split (x z : State d) : gd C β z x = G x + e x z :=
    reassemble C i (v C) β (helper C β) x z _ rfl
  have close (x : State d) (hx : ‖x-P.point‖ ≤ 1/8) (j : Site d) :
      |⟪x,v C j⟫-f j| ≤ 1/8 := by
    rw [← P.scores j]
    exact (score_close (row_norm C j)).trans hx
  have off (x : State d) (hx : ‖x-P.point‖ ≤ 1/8) (j : Site d) (hj : j ≠ i) :
      16*log C.h ≤ ⟪x,v C j⟫ := by
    linarith only [C.log_min,C.b_min,M.quiet j hj,(abs_le.mp (close x hx j)).1]
  have aux (x z : State d) (hx : ‖x-P.point‖ ≤ 1/8) (hz : ‖z-P.origin‖ ≤ 1/8) :
      16*log C.h ≤ ⟪x,helper C β z⟫ := by
    linarith only [C.h_pos,C.b_min,C.b_small,C.d_eq,P.helper_quiet hb hb' bound pos x z hx hz]
  have bp : 0 ≤ β := by linarith only [hb]
  have small : ‖e x z‖ ≤ 1/C.h^10 := by
    apply le_trans _ (mul_one (1/C.h^10)).le
    exact residual_le C i bp hb' zero_le_one
      (fun j hj => kick_small C _ _ (row_norm C j) (off x hx j hj))
      (kick_small C _ _ (P.helper_norm hb z hz) (aux x z hx hz))
  have eq : C.h*C.μ i*sigmoid (-⟪P.point,v C i⟫) = C.c*q := by
    rw [P.scores,M.coeff,← mul_assoc,mul_div_cancel₀ _ C.c_pos.ne']
  have ex := @expansion _ _ _ _ C i (v C i) P.point (row_norm C i)
    (by rw [gram,C.diag]) (by rw [P.scores]; exact M.score.1)
    (by rw [eq]; exact mul_le_mul_of_nonneg_left M.lower C.c_pos.le)
  have center : G P.point = P.point+(C.c*q) • v C i := by unfold G single; rw [eq]
  rw [← center]
  refine ⟨⟨i,selected C M _ (close x hx i)⟩,?_,?_,?_⟩
  · apply (ex hx (by norm_num)).trans
    have h := norm_sub_le_norm_sub_add_norm_sub (G x) (gd C β z x) (G P.point)
    rw [norm_sub_rev (G x) (gd C β z x),split,add_sub_cancel_left] at h
    rw [split]
    exact h.trans (by rw [add_comm]; gcongr)
  · intro h
    rw [split,h,add_sub_cancel_left]
    rwa [h] at small
  intro y w hy hw control
  have lip : ‖e x z-e y w‖ ≤ 1/C.h^10 * ‖x-y‖ := by
    have sy : ‖y‖ ≤ C.h^2 := by
      nlinarith only [norm_sub_norm_le y P.point,hy,P.norm_le bound,C.h_min,sq_nonneg (C.h-1)]
    have dh : ‖helper C β z-helper C β w‖ ≤ ‖x-y‖ := by
      apply (helper_lip C hb _ _).trans
      rw [div_mul_eq_mul_div,div_le_iff₀ C.h_pos]
      linarith only [control,mul_le_mul_of_nonneg_left C.h_min (norm_nonneg (x-y)),
        norm_nonneg (x-y)]
    unfold e
    rw [residual_sub]
    exact residual_le C i bp hb' (norm_nonneg (x-y)) (fun j hj =>
      kick_close C _ _ _ _ (row_norm C j) sy (off x hx j hj) (off y hy j hj) _
        (by rw [sub_self,norm_zero]; exact norm_nonneg _) le_rfl)
      (kick_close C _ _ _ _ (P.helper_norm hb _ hz) sy (aux x z hx hz) (aux y w hy hw) _ dh le_rfl)
  have l := ex hx hy
  have h := norm_sub_le (G x-G y+(e x z-e y w)) (e x z-e y w)
  rw [add_sub_cancel_right] at h
  rw [split,split,add_sub_add_comm]
  change ‖x-y‖ ≤ ‖G x-G y‖ at l
  linarith only [h,l,lip]

end LongTails.Proofs.LogisticNeighbor
