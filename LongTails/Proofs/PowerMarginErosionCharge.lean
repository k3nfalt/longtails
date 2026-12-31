import LongTails.Proofs.PowerMarginErosion

open Real

namespace LongTails.Proofs.PowerMarginErosion

lemma deficit {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p/2 ≤ 1-exp (-p) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp p) (exp_pos (-p)).le
  rw [←exp_add,add_neg_cancel,exp_zero] at he
  have ht := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hp.2) hp.1
  apply le_of_mul_le_mul_left _ (show 0 < 1+p by linarith [hp.1])
  linarith only [ht,he]

lemma charge {F G f g C p y t : ℝ}
    (hC : 0 ≤ C) (hp : p ∈ Set.Icc (0:ℝ) 1) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h₁ : F=(1-exp (-p))*f) (h₂ : G=(1-exp (-(1000*p)))*g)
    (h₃ : g*y ≤ C*(t+f)) :
    G*y ≤ C*2000*(t+F) := by
  have he : 1-exp (-(1000*p)) ≤ 1000*p := by linarith [add_one_le_exp (-(1000*p))]
  rw [h₂,mul_assoc,h₁]
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg hg hy)).trans
    ((mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by norm_num) hp.1)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (deficit hp) (mul_nonneg hC hf),
    mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hC ht),mul_nonneg hC ht]

lemma cost {F G F' G' C L α u n : ℝ} (hC : 0 ≤ C)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hL : L*u = 1)
    (hα : α ∈ Set.Icc (exp (-L)) ((2:ℝ)^(-24:ℤ)))
    (hn : n ≤ exp L) (hf : 0 < F) (hf' : F' ∈ Set.Icc ((1-16*α)*F) F) (h₀ : 0 ≤ F')
    (hg : G' ≤ C*exp (-(2^24*α))*F'^(1-u))
    (hh : G*(exp (-(2*L))*F)^u ≤ G'*(exp (-(2*L))*F)^u +
      C*exp (u/64)*2000*(n*(exp (-(2*L))*F)+(F-F'))) :
    G ≤ C*F^(1-u) := by
  have ha := (exp_pos _).le.trans hα.1
  have h₁ : n*(exp (-(2*L))*F)+(F-F') ≤ 17*α*F := by
    have hn' := mul_le_mul_of_nonneg_right hn (exp_pos (-(2*L))).le
    rw [←exp_add,show L + -(2*L) = -L by ring] at hn'
    linarith only [mul_le_mul_of_nonneg_right (hn'.trans hα.1) hf.le,hf'.1]
  have h₂ : exp (u/64) ≤ 3 :=
    (exp_le_exp.mpr (show u/64 ≤ 1 by linarith [hu.2])).trans (by linarith [exp_one_lt_d9])
  have he : exp (-(2*L)) ^ u = exp (-2) := by
    rw [←exp_mul]
    exact congrArg exp (by linarith only [hL])
  have ht : F^(1-u)*(exp (-(2*L))*F)^u = exp (-2)*F := by
    rw [mul_rpow (exp_pos _).le hf.le,he,mul_left_comm,←rpow_add hf,sub_add_cancel,rpow_one]
  have ha' := mul_le_mul_of_nonneg_left (rpow_le_rpow h₀ hf'.2 (sub_nonneg.mpr hu.2))
    (mul_nonneg hC (exp_pos (-(2^24*α))).le)
  have hb := mul_le_mul_of_nonneg_right (hg.trans ha') (show 0 ≤ (exp (-(2*L))*F)^u by positivity)
  have hc := deficit (p:=2^24*α) ⟨by positivity,by norm_num at hα ⊢; linarith [hα.2]⟩
  have hd : 1/9 ≤ exp (-2) := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  apply le_of_mul_le_mul_right _ (show 0 < (exp (-(2*L))*F)^u by positivity)
  rw [mul_assoc,ht] at hb ⊢
  have hw := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ C*exp (u/64)*2000 by positivity)
  have hg' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C*α*F by positivity)
  have hj := mul_le_mul_of_nonneg_left hc (show 0 ≤ C*exp (-2)*F by positivity)
  have hk := mul_le_mul_of_nonneg_left hd (show 0 ≤ C*α*F by positivity)
  have hs : C*exp (u/64)*2000*(17*α*F) ≤ C*(exp (-2)*F)-C*exp (-(2^24*α))*(exp (-2)*F) := by
    linarith only [hg',hj,hk,show 0 ≤ C*α*F by positivity]
  exact hh.trans ((add_le_add hb (hw.trans hs)).trans_eq (by ring))

end LongTails.Proofs.PowerMarginErosion
