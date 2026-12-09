import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LogisticUniformCollision.ShortSeed

open Real

noncomputable def errorBound (B δ:ℝ) (j:ℕ):ℝ:=(1000*(1+300*δ)^j-100)/B

lemma bound_step {B δ:ℝ} (bp:0<B) (dp:0≤δ) (j:ℕ) :
    (1+300*δ)*errorBound B δ j+10000*δ/B≤errorBound B δ (j+1) :=by
  dsimp only [errorBound];rw [pow_succ]
  field_simp [bp.ne'];nlinarith only [mul_nonneg dp bp.le,dp]

lemma bound_cap {B δ c:ℝ} (bp:1≤B) (dp:0≤δ) (cp:1≤c) (thermal:10^7*exp (1800*c*δ)≤log B)
    (j:ℕ) (le:j≤⌈5*c⌉₊) :
    0≤errorBound B δ j ∧ B*errorBound B δ j≤log B/10000 ∧ errorBound B δ j≤1/10000 :=by
  have b:0<B:=by linarith only [bp]
  have d0:0≤1+300*δ:=by linarith only [dp]
  have q0:1≤(1+300*δ)^j:=one_le_pow₀ (by linarith only [dp])
  have small:(j:ℝ)≤6*c:=by
    calc (j:ℝ) ≤ (⌈5*c⌉₊:ℝ):=by exact_mod_cast le
         _≤6*c:=by linarith only [Nat.ceil_lt_add_one (by linarith only [cp]:0≤5*c),cp]
  have ut:1+300*δ≤exp (300*δ):=by linarith only [add_one_le_exp (300*δ)]
  have pow:(1+300*δ)^j≤exp (1800*c*δ):=by
    apply (pow_le_pow_left₀ d0 ut j).trans
    rw [←exp_nat_mul]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right small dp]
  have eq:B*errorBound B δ j=1000*(1+300*δ)^j-100:=by dsimp only [errorBound];field_simp [b.ne']
  have a:0≤errorBound B δ j:=nonneg_of_mul_nonneg_right (by linarith only [eq,q0]) b
  have u:B*errorBound B δ j≤log B/10000:=by linarith only [eq,pow,thermal]
  refine ⟨a,u,?_⟩
  apply (mul_le_mul_iff_right₀ b).mp
  linarith only [u,log_le_sub_one_of_pos b]

end LogisticUniformCollision.ShortSeed
