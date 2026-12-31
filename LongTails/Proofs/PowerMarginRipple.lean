import LongTails.Proofs.PowerMarginMoment
import LongTails.Proofs.PowerMarginChaining

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRipple

variable {f g : ℝ → ℝ} {a b B : ℝ}

lemma mvt {f' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc a b, |f' t| ≤ B) :
    |f b-f a| ≤ B*(b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f f' hab
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => hf t)
  have ht := h c (Ioo_subset_Icc_self hc)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hab)] at ht
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp ht

lemma recover {g' f' : ℝ → ℝ} {L M r : ℝ} (hr : 0 < r)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hu : ∀ t ∈ Icc 0 r, |f t - g t| ≤ L*r)
    (hv : ∀ t ∈ Icc 0 r, |f' t - f' 0| ≤ M*r)
    (hw : ∀ t ∈ Icc 0 r, |g' t - g' 0| ≤ M*r) :
    |f' 0 - g' 0| ≤ 2*L + 2*M*r := by
  have hd (t) := (hf t).sub (hg t)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t) (fun t => f' t-g' t) hr
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  have ht : |f' c - g' c| ≤ 2*L := by
    rw [he,sub_zero,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    apply (abs_sub _ _).trans
    linarith only [hu 0 (left_mem_Icc.mpr hr.le),hu r (right_mem_Icc.mpr hr.le)]
  have hj := Ioo_subset_Icc_self hc
  have hi := abs_sub_le (f' 0) (f' c) (g' 0)
  rw [abs_sub_comm (f' 0) (f' c)] at hi
  linarith only [hi,abs_sub_le (f' c) (g' c) (g' 0),ht,hv c hj,hw c hj]

def Smooth (f : ℝ → ℝ) := ∀ n : ℕ, ContDiff ℝ n f

lemma hd {k : ℕ} (hf : Smooth f) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((hf (k+1)).differentiable_iteratedDeriv' k t).hasDerivAt

lemma change_bound {k : ℕ} (hf : Smooth f) {t : ℝ} (ht : t ∈ Icc 0 b)
    (hb : 0 ≤ B) (h : ∀ u ∈ Icc 0 b, |iteratedDeriv (k+1) f u| ≤ B) :
    |iteratedDeriv k f t - iteratedDeriv k f 0| ≤ B*b := by
  rcases ht.1.eq_or_lt with he | he
  · rw [← he,sub_self,abs_zero]
    exact mul_nonneg hb (ht.1.trans ht.2)
  have hu := mvt he (hd hf) (fun u hu => h u ⟨hu.1,hu.2.trans ht.2⟩)
  rw [sub_zero] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left ht.2 hb)

lemma compare {r J : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hj : 1 ≤ J)
    (hf : Smooth f) (hg : Smooth g)
    (hb : ∀ t ∈ Icc 0 (2*r), |f t - g t| ≤ 2*J*r^4)
    (hc : ∀ t ∈ Icc 0 (2*r), ∀ k : ℕ, k ≤ 3 →
      |iteratedDeriv k f t| ≤ J^k ∧ |iteratedDeriv k g t| ≤ J^k)
    (k : ℕ) (hk : k ≤ 2) :
    |iteratedDeriv k f 0 - iteratedDeriv k g 0| ≤ 16*J^3*r := by
  have hj' : 0 < J := by linarith
  have he (u) (hu : u ∈ Icc 0 r) :
      |iteratedDeriv 1 f u - iteratedDeriv 1 g u| ≤ 6*J^2*r^2 := by
    have ht (t) (ht : t ∈ Icc 0 (r^2)) : u+t ∈ Icc 0 (2*r) := by
      exact ⟨add_nonneg hu.1 ht.1, by nlinarith [hu.2,ht.2]⟩
    have hs (F : ℝ → ℝ) (hs : Smooth F) : Smooth (fun t => F (u+t)) :=
      fun n => (hs n).comp (contDiff_const.add contDiff_id)
    have hw := recover (M:=J^2) (L:=2*J*r^2) (r:=r^2) (by positivity)
      (hd (k:=0) (hs f hf)) (hd (k:=0) (hs g hg))
    simp only [iteratedDeriv_zero,iteratedDeriv_comp_const_add,add_zero] at hw
    refine (hw ?_ ?_ ?_).trans ?_
    · intro t ht'
      exact (hb _ (ht t ht')).trans (by exact le_of_eq (by ring))
    · intro t hatt
      have hd' := change_bound (hs f hf) (k:=1) hatt (sq_nonneg J)
        (fun s h => by rw [iteratedDeriv_comp_const_add]; exact (hc _ (ht s h) 2 (by decide)).1)
      simpa only [iteratedDeriv_comp_const_add,add_zero] using hd'
    · intro t hatt
      have hd' := change_bound (hs g hg) (k:=1) hatt (sq_nonneg J)
        (fun s h => by rw [iteratedDeriv_comp_const_add]; exact (hc _ (ht s h) 2 (by decide)).2)
      simpa only [iteratedDeriv_comp_const_add,add_zero] using hd'
    nlinarith [mul_le_mul_of_nonneg_right (show J ≤ J^2 by nlinarith) (sq_nonneg r)]
  have hy := mul_le_mul_of_nonneg_right (show J^2 ≤ J^3 by
    exact pow_le_pow_right₀ hj (by decide)) hr.le
  have hz := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) (sq_nonneg J)
  have hs (t) (ht : t ∈ Icc 0 r) : t ∈ Icc 0 (2*r) := ⟨ht.1,by linarith [ht.2]⟩
  interval_cases k
  · simp only [iteratedDeriv_zero]
    have ha := mul_le_mul (show J ≤ J^3 from le_self_pow₀ hj (by decide))
      (pow_le_of_le_one hr.le hr' (show 4 ≠ 0 by decide)) (by positivity) (by positivity)
    linarith [hb 0 (left_mem_Icc.mpr (by positivity)),
      show 0 ≤ J^3*r by positivity]
  · linarith only [he 0 (left_mem_Icc.mpr hr.le),hy,hz,show 0 ≤ J^3*r by positivity]
  have hw := recover (M:=J^3) (L:=6*J^2*r) hr (hd (k:=1) hf) (hd (k:=1) hg)
    (fun t h => (he t h).trans (by exact le_of_eq (by ring)))
    (fun t htt => change_bound (k:=2) hf htt (by positivity)
      (fun s h => (hc _ (hs s h) 3 (by decide)).1))
    (fun t htt => change_bound (k:=2) hg htt (by positivity)
      (fun s h => (hc _ (hs s h) 3 (by decide)).2))
  exact hw.trans (by linarith only [hy,show 0 ≤ J^3*r by positivity])

end LongTails.Proofs.PowerMarginRipple
