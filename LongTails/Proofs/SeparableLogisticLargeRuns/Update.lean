import LongTails.Proofs.SeparableLogisticPairRuns.Stage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns SeparableLogisticPairRuns.Plan

lemma wt_hasDeriv (x : ℝ) : HasDerivAt wt (-(wt x * (1 - wt x))) x := by
  have d : HasDerivAt (fun y => (1 + exp y)⁻¹) (-(exp x) / (1 + exp x)^2) x :=
    ((hasDerivAt_exp x).const_add 1).inv (by positivity)
  have e : wt = fun y => (1 + exp y)⁻¹ := by funext y; simp [wt]
  rw [e]
  convert d using 1
  have := exp_pos x
  field_simp
  ring

lemma wt_slope {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, wt x - wt y = wt z * (1 - wt z) * (y - x) := by
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope wt _ h
    (fun t _ => (wt_hasDeriv t).continuousAt.continuousWithinAt) (fun t _ => wt_hasDeriv t)
  refine ⟨z, hz, ?_⟩
  rw [eq_div_iff (by linarith)] at e
  linarith

lemma wt_close {e x y : ℝ} (h : (e ≤ x ∧ e ≤ y) ∨ (x ≤ -e ∧ y ≤ -e)) :
    |wt x - wt y| ≤ exp (-e) * |x - y| := by
  wlog o : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this (by tauto) (by linarith)
  rcases o.eq_or_lt with rfl | o
  · simp
  obtain ⟨z, ⟨z0, z1⟩, s⟩ := wt_slope o
  have a := wt_pos z
  have b := wt_lt_one z
  have c : wt z * (1 - wt z) ≤ exp (-e) := by
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · have := (wt_le_exp z).trans (exp_le_exp.mpr (by linarith : -z ≤ -e))
      nlinarith
    · have := (wt_le_exp (-z)).trans (exp_le_exp.mpr (by linarith : -(-z) ≤ -e))
      rw [← wt_compl] at this
      nlinarith
  rw [s, abs_of_nonneg (mul_nonneg (mul_nonneg a.le (by linarith)) (by linarith)),
    abs_sub_comm, abs_of_pos (by linarith)]
  exact mul_le_mul_of_nonneg_right c (by linarith)

lemma wt_spread {m x y : ℝ} (m0 : 0 ≤ m) (hx : wt x ∈ Icc m (1 - m)) (hy : wt y ∈ Icc m (1 - m)) :
    m * (1 - m) * |x - y| ≤ |wt x - wt y| := by
  wlog o : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (wt x)]
    exact this hy hx (by linarith)
  rcases o.eq_or_lt with rfl | o
  · simp
  obtain ⟨z, ⟨z0, z1⟩, s⟩ := wt_slope o
  have a := (hy.1).trans (wt_anti z1.le)
  have b := (wt_anti z0.le).trans hx.2
  have c : m * (1 - m) ≤ wt z * (1 - wt z) := by nlinarith
  rw [s, abs_of_nonneg (mul_nonneg ((mul_nonneg m0 (by linarith)).trans c) (by linarith)),
    abs_sub_comm, abs_of_pos (by linarith)]
  exact mul_le_mul_of_nonneg_right c (by linarith)

structure Large (F : Plan) : Prop where
  scale : F.d * F.H = 10^44
  size : F.c * log F.H ≤ 10^36*F.B

variable {F : Plan} {a b : ℝ} {w u : State}

namespace Large

variable (G : Large F)

include G

lemma power : 10^8 * log F.H ≤ F.B*F.d := by
  apply le_of_mul_le_mul_right _ F.H0
  have h := mul_le_mul_of_nonneg_right F.high (by linarith only [F.log_big] : 0 ≤ log F.H)
  rw [mul_assoc F.B, G.scale]
  linarith only [G.size, h]

lemma heat : 4*10^10 ≤ F.B*F.d := by linarith only [G.power, F.log_big]

lemma error : F.c * F.ν ≤ 1/10^20 := by
  have h : F.c ≤ 10^36*F.B := by nlinarith only [G.size,F.log_big,F.c0,F.B0]
  have e : F.B * F.ν ≤ 1/10^100 := by
    have := F.B0
    unfold ν
    field_simp
    linarith only [F.B_big]
  linarith only [mul_le_mul_of_nonneg_right h F.ν0.le, e]

lemma tiny : F.ν ≤ F.d / 10^20 := by
  apply le_of_mul_le_mul_right _ F.c0
  linarith only [F.wide, G.error]

lemma saturated : exp (-(F.B*(F.d/10^4))) ≤ F.ν := by
  have prod := mul_pos F.B0 F.d0
  have size : 10^5 ≤ √(F.B*F.d) := le_sqrt_of_sq_le (by linarith only [G.heat])
  have logb := log_le_sub_one_of_pos (sqrt_pos.mpr prod)
  rw [log_sqrt prod.le] at logb
  have est : log F.B ≤ log (F.B*F.d) + log F.H := by
    rw [← log_mul prod.ne' F.H0.ne']
    apply log_le_log F.B0
    rw [mul_assoc, G.scale]
    linarith only [F.B0]
  rw [exp_neg, ν, ← one_div]
  apply one_div_le_one_div_of_le (pow_pos F.B0 2)
  rw [← log_le_iff_le_exp (pow_pos F.B0 2), log_pow]
  norm_num
  nlinarith only [size, logb, est, sq_sqrt prod.le, G.power, G.heat]

lemma target : 3/F.H^2 < F.d/100 := by
  rw [div_lt_iff₀ (pow_pos F.H0 2)]
  have h := congrArg (fun x => x * F.H) G.scale
  change F.d*F.H*F.H = 10^44*F.H at h
  linarith only [h, F.big]

lemma cold {x : ℝ} (h : F.d/10^4 ≤ x) : wt (F.B*x) ≤ F.ν := F.cold h G.saturated
lemma hot {x : ℝ} (h : x ≤ -(F.d/10^4)) : 1-F.ν ≤ wt (F.B*x) := F.hot h G.saturated

lemma grow {x y : ℝ} (hx : wt (F.B*x) ∈ Icc (F.d/100) (1-F.d/100))
    (hy : wt (F.B*y) ∈ Icc (F.d/100) (1-F.d/100)) :
    10^7 * |x-y| ≤ |wt (F.B*x) - wt (F.B*y)| := by
  apply le_trans _ (wt_spread (by linarith only [F.d0]) hx hy)
  rw [← mul_sub, abs_mul, abs_of_pos F.B0, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have e : (1:ℝ)/2 ≤ 1 - F.d/100 := by linarith only [F.thin]
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos F.B0 F.d0).le, G.heat]

def Same (F : Plan) (x y : ℝ) :=
  (F.d/10^4 ≤ x ∧ F.d/10^4 ≤ y) ∨ (x ≤ -(F.d/10^4) ∧ y ≤ -(F.d/10^4))

lemma same {x y K : ℝ} (h : Same F x y) (e : |x-y| ≤ 5*K) :
    |wt (F.B*x)-wt (F.B*y)| ≤ K/10^10 := by
  have g : (F.B*(F.d/10^4) ≤ F.B*x ∧ F.B*(F.d/10^4) ≤ F.B*y) ∨
      (F.B*x ≤ -(F.B*(F.d/10^4)) ∧ F.B*y ≤ -(F.B*(F.d/10^4))) := by
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left hx F.B0.le, mul_le_mul_of_nonneg_left hy F.B0.le⟩
    · rw [← mul_neg]
      exact Or.inr ⟨mul_le_mul_of_nonneg_left hx F.B0.le, mul_le_mul_of_nonneg_left hy F.B0.le⟩
  apply (wt_close g).trans
  rw [← mul_sub, abs_mul, abs_of_pos F.B0, ← mul_assoc, mul_comm _ F.B]
  have k0 : 0 ≤ K := by linarith only [e,abs_nonneg (x-y)]
  have t := (mul_le_mul_of_nonneg_left G.saturated F.B0.le).trans F.steep
  linarith only [mul_le_mul t e (abs_nonneg _) (by norm_num),k0]

end Large

lemma S_change (F : Plan) (ha : a ∈ Range) (hb : b ∈ Range) :
    |F.S a - F.S b| ≤ 200/F.c * |a-b| := by
  have eq {x : ℝ} (h : x ∈ Range) : F.S x * F.denom x = 9*(1+x)^2 :=
    div_mul_cancel₀ _ (F.denom_pos h).ne'
  have e : (F.S a - F.S b)*F.denom a = (9 + F.S b/F.d)*(2+a+b)*(a-b) := by
    have id := eq hb
    rw [sub_mul, eq ha]
    unfold denom at id ⊢
    linear_combination -id
  have hi : F.S b / F.d ≤ 8 := by
    rw [div_le_iff₀ F.d0]
    apply (F.S_mem hb).2.trans
    rw [div_le_iff₀ F.c0]
    linarith only [F.wide]
  have p := div_pos (F.S_pos hb) F.d0
  apply le_of_mul_le_mul_right _ (F.denom_pos ha)
  rw [← abs_of_pos (F.denom_pos ha), ← abs_mul, e, abs_mul, abs_mul, abs_of_pos (by linarith only [p] :
      0 < 9+F.S b/F.d), abs_of_pos (by linarith only [ha.1,hb.1] : 0 < 2+a+b),
    abs_of_pos (F.denom_pos ha), mul_right_comm (200/F.c)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ F.c0]
  have k : (9+F.S b/F.d)*(2+a+b) ≤ 100 := by nlinarith only [hi,p,ha.2,hb.2]
  linarith only [mul_le_mul_of_nonneg_right k F.c0.le,(F.denom_mem ha).1]

end LongTails.Proofs.SeparableLogisticLargeRuns
