import LongTails.Proofs.PowerMarginPanelSession

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

structure Scale where
  L : ℝ
  σ : ℝ
  s : ℝ
  δ : ℝ
  hL : 2^20 ≤ L
  hσ : exp (-L) ≤ σ
  hs : σ ≤ s
  small : s ≤ 1
  hδ : 0 ≤ δ

namespace Scale

variable (C : Scale)

lemma high : 1024 ≤ C.L := by linarith [C.hL]
lemma one : 1 ≤ C.L := by linarith [C.high]
lemma pos : 0 < C.L := by linarith [C.high]
lemma sig : C.σ ∈ Set.Ioc (0:ℝ) 1 := ⟨(exp_pos _).trans_le C.hσ,C.hs.trans C.small⟩
lemma spos : 0 < C.s := C.sig.1.trans_le C.hs

lemma grow {a b : ℝ} (h : a+1 ≤ b) : 1024*exp (a*C.L) ≤ exp (b*C.L) := by
  have hh : 1024 ≤ exp C.L := by linarith [C.high,add_one_le_exp C.L]
  refine le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le) ?_
  rw [←exp_add,exp_le_exp]
  nlinarith [C.pos]

noncomputable def width : Width where
  τ := exp (-(4*C.L))
  q := exp (-(8*C.L))
  u := exp (-(3*C.L))
  fresh := exp_pos _
  pos := exp_pos _
  slack := by
    have h := C.grow (a:=-8) (b:=-3) (by norm_num)
    rw [neg_mul,neg_mul] at h
    linarith [exp_pos (-(8*C.L))]

lemma fine : C.width.q ≤ C.σ*C.L^2*C.width.τ := by
  have he : 1 ≤ C.L^2 := one_le_pow₀ C.one
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul C.hσ he (by norm_num) C.sig.1.le) C.width.fresh.le)
  simp only [width,mul_one,←exp_add,exp_le_exp]
  linarith [C.pos]

lemma coarse : 32 ≤ C.width.τ*exp (8*C.L) := by
  change 32 ≤ exp (-(4*C.L))*exp (8*C.L)
  rw [←exp_add]
  linarith [C.high,add_one_le_exp (-(4*C.L)+8*C.L)]

lemma guide {r : ℝ} (hr : r ≤ exp C.L) : C.width.τ*r ≤ C.width.u := by
  refine le_trans (mul_le_mul_of_nonneg_left hr C.width.fresh.le) ?_
  simp only [width,←exp_add,exp_le_exp]
  linarith

lemma ample {r : ℝ} (hr : r ≤ exp C.L) :
    r+4*C.width.u+14*(C.s*C.L^2) ≤ exp (2*C.L) := by
  have h₁ : C.width.u ≤ 1 := exp_le_one_iff.mpr (by linarith [C.pos])
  have h₂ : C.L^2 ≤ 4*exp C.L := by
    rw [show C.L = 2*(C.L/2) by ring,mul_pow,two_mul (C.L/2),exp_add,←sq]
    apply mul_le_mul (by norm_num) _ (by positivity) (by norm_num)
    exact pow_le_pow_left₀ (by linarith [C.pos]) (by linarith [add_one_le_exp (C.L/2)]) _
  have h₃ := C.grow (a:=1) (b:=2) (by norm_num)
  rw [one_mul] at h₃
  linarith [mul_le_mul_of_nonneg_right C.small (sq_nonneg C.L),C.high,add_one_le_exp C.L]

end Scale

end LongTails.Proofs.PowerMarginPanel
