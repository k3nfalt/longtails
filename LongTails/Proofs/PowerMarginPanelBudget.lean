import LongTails.Proofs.PowerMarginPanelSignal

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

structure Limit (k d n : ℕ) : Prop where
  hk : (k:ℝ) ≤ exp C.L
  hd : k*(d:ℝ) ≤ exp C.L
  ht : 2*(n:ℝ) ≤ exp C.L
  tight : 2*(2*C.r/(C.s/normer C.s)) ≤ (2^20*C.L^8)⁻¹
  angle : 2*(17*C.α) ∈ Set.Icc (exp (-(8*C.L))) ((2:ℝ)^(-24:ℤ))
  scale : 2^120*C.L^10*C.s ≤ 1
  minSize : 2^60*C.L^5 ≤ k*(d:ℝ)
  calls : 2^60*C.L^9*n*C.δ^2 ≤ k*(d:ℝ)
  extra : 2^20*n*exp (-C.L) ≤ 1

noncomputable def totalFee (k d n : ℕ) :=
  64*C.L*(2*n*(exp (-9*C.L)+C.δ^2*2^22*C.L^8)+n*C.δ^2) +
  2^37*C.L^4*(2+2^36*((k:ℝ)*d+1)*(8*C.L)*C.α+n*C.δ^2) + C.rent k n

variable {C} {n : ℕ}

lemma Limit.expand (h : C.Limit k d n) : k+1 ≤ exp (2*C.L) := by
  have hh := C.grow (a:=1) (b:=2) (by norm_num)
  rw [one_mul] at hh
  linarith [C.high,h.hk,add_one_le_exp C.L]

lemma Limit.precise (h : C.Limit k d n) : 6*n*exp (-10*C.L) ≤ C.width.q := by
  change _ ≤ exp (-(8*C.L))
  have ht := mul_le_mul_of_nonneg_right h.ht (exp_pos (-10*C.L)).le
  have hh : 3*(exp C.L * exp (-10*C.L)) ≤ exp (-(8*C.L)) := by
    rw [←exp_add,show C.L + -10*C.L = -9*C.L by ring,←neg_mul]
    linarith [C.grow (a:=-9) (b:=-8) (by norm_num),exp_pos (-9*C.L)]
  linarith only [ht,hh]

lemma Limit.main (h : C.Limit k d n) : C.totalFee k d n ≤ k*(d:ℝ)/256 := by
  have hl := C.pos
  have hl' := C.one
  have hr := C.spos
  have hd : 1 ≤ k*(d:ℝ) := le_trans (by linarith [one_le_pow₀ hl' (n:=5)]) h.minSize
  have ht : k*(d:ℝ)+1 ≤ 2*(k*d:ℝ) := by linarith
  have hn : 2^20*n*exp (-9*C.L) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
      (by positivity : 0 ≤ 2^20*(n:ℝ))) h.extra
  have h₁ := mul_le_mul_of_nonneg_right hn hl.le
  have h₂ := mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg (α:=ℝ) k)
  have h₃ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ C.L^7*C.s)
  have h₄ := mul_le_mul_of_nonneg_right h.scale (by positivity : 0 ≤ k*(d:ℝ))
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl' (show 7 ≤ 10 by decide))
    (by positivity : 0 ≤ k*(d:ℝ)*C.s)
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl' (show 4 ≤ 9 by decide))
    (by positivity : 0 ≤ n*C.δ^2)
  have h₇ := mul_le_mul_of_nonneg_right (le_self_pow₀ hl' (show 9 ≠ 0 by decide))
    (by positivity : 0 ≤ n*C.δ^2)
  have h₈ := mul_le_mul_of_nonneg_right (one_le_pow₀ hl' (n:=9))
    (by positivity : 0 ≤ n*C.δ^2)
  have h₉ : k ≤ k*(d:ℝ) := by
    have hn' : 1 ≤ d := Nat.pos_of_ne_zero (by intro h₀; norm_num [h₀] at hd)
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn')
  unfold totalFee α rent
  linarith only [h.minSize,h.calls,hd,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hl,
    pow_le_pow_right₀ hl' (show 4 ≤ 5 by decide),le_self_pow₀ hl' (show 5 ≠ 0 by decide),
    show 0 ≤ (k:ℝ) by positivity,show 0 ≤ (n:ℝ)*C.δ^2 by positivity,show 0 ≤ C.L^4 by positivity]

end Scale

end LongTails.Proofs.PowerMarginPanel
