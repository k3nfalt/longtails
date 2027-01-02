import LongTails.Proofs.MeanLogisticBarrier

open LongTails.Setups.SeparableLogisticLossGDExpectation
open LongTails.Proofs.SeparableLogisticOscillation
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

namespace Family

variable (D : Family p) {w v : Point p} {B η : ℝ} {t : ℕ}

lemma launch_weight (L : D.Large B w t) : 1/2 ≤ D.V w := by
  have bp : 0 < B := by linarith [L.big]
  have h := (D.scores B w bp).2.2.2
  have hp := mul_nonneg (mul_nonneg D.q_bounds.1
    (show 0 ≤ D.k by linarith [D.k_bounds.1])) L.hy
  have a := sigmoid_monotone (neg_nonneg.mpr (show ⟪w,D.launch⟫ ≤ 0 from
    h.trans_le (mul_nonpos_of_nonneg_of_nonpos bp.le (by linarith [L.hx,L.hu]))))
  rw [sigmoid_zero] at a
  unfold V
  linarith

lemma launch_floor (L : D.Large B w t) (eq : B = η*p.R^2)
    (gp : 0 < p.γ) (ratio : 8*p.γ ≤ p.R) (hu : -D.G.m/64 ≤ D.U B w) :
    5*D.k ≤ D.U B (step D.rows η w) := by
  have bp : 0 < B := by linarith [L.big]
  rw [D.moveU L.rp bp eq]
  have m := D.freq.1
  have e := mul_le_mul (mul_le_mul (D.b_bounds gp ratio).1 D.order m.le (sq_nonneg _))
    (D.launch_weight L) (by norm_num) (mul_nonneg (sq_nonneg _) D.freq.2.2.1.le)
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith [D.low]) D.high 2) m.le
  unfold k
  linarith

lemma weak (bp : 0 < B) (hx : |D.X B v| ≤ 1/2^26)
    (ready : D.c = 0 ∨ (5*D.k ≤ D.U B v ∧ |D.Y B v| ≤ 2)) :
    |-(D.c*D.V v)| ≤ tail (B*D.k) (|D.Y B v|+1) := by
  have kp : 0 < D.k := by linarith [D.k_bounds.1]
  rcases ready with h|⟨hu,hy⟩
  · rw [h,zero_mul,neg_zero,abs_zero]
    exact (exp_pos _).le
  have he : D.q*D.k*D.Y B v ≤ D.k := by
    apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy)
      (mul_nonneg D.q_bounds.1 kp.le))
    linarith only [mul_le_mul_of_nonneg_right D.q_bounds.2 kp.le]
  have h : B*D.k*(|D.Y B v|+1) ≤ ⟪v,D.launch⟫ := by
    rw [(D.scores B v bp).2.2.2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ bp.le
    linarith only [mul_le_mul_of_nonneg_left hy kp.le,hu,he,(abs_le.mp hx).1,D.k_bounds.1]
  have hv : 0 ≤ D.V v := sigmoid_nonneg _
  rw [abs_neg, abs_of_nonneg (mul_nonneg D.cl hv)]
  apply (mul_le_of_le_one_left hv (by linarith [D.ch] : D.c ≤ 1)).trans
  have le := (sigmoid_tail (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ ⟪v,D.launch⟫ from le_trans (by positivity) h)).2
  rw [one_mul, tail, one_mul] at le
  exact le.trans (exp_le_exp.mpr (neg_le_neg h))

lemma locked (L : D.Large B w t) (eq : B = η*p.R^2)
    (k j : ℕ) (kt : k ≤ t)
    (first : band (B*D.k) j (D.Y B ((step D.rows η)^[k] w)))
    (quiet : D.c = 0 ∨ (5*D.k ≤ D.U B ((step D.rows η)^[k] w) ∧ j ≤ 1)) :
    ¬ D.Near B ((step D.rows η)^[t] w) := by
  intro hit
  obtain ⟨_,small,hx⟩ := D.barrier L eq hit
  have bp : 0 < B := by linarith [L.big]
  have kp : 0 < D.k := by linarith [D.k_bounds.1]
  have hk : 2^24 ≤ B*D.k := by
    linarith only [mul_le_mul L.big D.k_bounds.1 (by norm_num) bp.le]
  have hb (i : ℕ) (hi : k ≤ i) (ht : i ≤ t) :
      band (B*D.k) (j-(i-k)) (D.Y B ((step D.rows η)^[i] w)) := by
    induction i, hi using Nat.le_induction with
    | base => simpa
    | succ i hi ih =>
      specialize ih (by omega)
      let v := (step D.rows η)^[i] w
      have xv := hx i (by omega)
      have hh : |D.H B v| ≤ 1/1024 := by
        rw [H, abs_div, abs_of_pos kp, div_le_iff₀ kp, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
        unfold v
        linarith only [xv,D.k_bounds.1]
      have he : D.c = 0 ∨ (5*D.k ≤ D.U B v ∧ |D.Y B v| ≤ 2) := by
        rcases quiet with e|⟨u,hj⟩
        · exact Or.inl e
        have hu := (D.progress L.rp bp eq ((step D.rows η)^[k] w) (i-k)).2.2
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi] at hu
        refine Or.inr ⟨u.trans hu, ih.2.trans ?_⟩
        have hj' : ((j-(i-k):ℕ):ℝ) ≤ 1 := by exact_mod_cast (by omega : j-(i-k) ≤ 1)
        have h0 : exp (-((j-(i-k):ℕ):ℝ)) ≤ 1 := exp_le_one_iff.mpr (by simp)
        linarith only [h0,hj',show 0 < tail (B*D.k) (1/4) from exp_pos _]
      rw [show j-(i+1-k) = j-(i-k)-1 by omega, Function.iterate_succ_apply', D.moveY L.rp bp eq]
      exact band_next hk hh ih (D.weak bp (xv.trans (by norm_num)) he)
  have lo := (hb t kt le_rfl).1
  linarith [Nat.cast_nonneg (α:=ℝ) (j-(t-k))]

end Family

end

end LongTails.Proofs.MeanLogistic
