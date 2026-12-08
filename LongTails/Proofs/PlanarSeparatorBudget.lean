import LongTails.Proofs.PlanarSeparatorGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

open OracleTemplate
open LongTails.Setups.TunedSeparatorGD LongTails.Algorithms.PlanarTunedSeparatorGD
open LongTails.Proofs.TunedSeparatorGDUpper LongTails.Proofs.PlanarSeparatorGeometry

namespace LongTails.Proofs.PlanarSeparatorBudget

lemma tuned_bound (p : Params) (hn : 128 ≤ (p.n : ℕ)) (hg : 0 < p.γ) (hR : 8*p.γ ≤ p.R) :
    logTerm p ≤ stepSize p * p.R^2 ∧
    planar p ≤ 128 * (p.n * (p.R/p.γ) + (p.R/p.γ)^2 * Real.log p.n) := by
  let x := p.R/p.γ
  have hx : 8 ≤ x := by dsimp [x]; rwa [le_div_iff₀ hg]
  have hx0 : 0 < x := by linarith
  have hn' : 128 ≤ (p.n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < p.n := by linarith
  have hx2 : p.R^2/p.γ^2 = x^2 := by dsimp [x]; rw [div_pow]
  have hstep : stepSize p * p.R^2 = p.n * x^2 := by dsimp [stepSize,x]; ring
  have hl : logTerm p ≤ 6*p.n := by
    unfold logTerm
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.exp 1 * (p.n : ℝ))
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hn0.le]
  have hl' : logTerm p ≤ stepSize p * p.R^2 := by
    rw [hstep]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hx 2) hn0.le
    exact hl.trans (by linarith)
  refine ⟨hl',?_⟩
  have hlogn := Real.log_le_sub_one_of_pos hn0
  have hlogx := Real.log_le_sub_one_of_pos hx0
  have hlog9 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)
  have hL : Real.log (p.n*x^2 + 8*p.n*x^2) ≤ 8 + p.n + 2*x := by
    rw [show (p.n : ℝ)*x^2 + 8*p.n*x^2 = (9*p.n)*x^2 by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hn0.ne',
      Real.log_pow]
    norm_num1
    linarith
  have hlg : Real.log (1 + (p.n : ℝ)) ≤ 2*Real.log p.n := by
    rw [← show Real.log ((p.n : ℝ)^2) = 2*Real.log p.n by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    nlinarith [sq_nonneg ((p.n : ℝ)-2)]
  have hc : 0 ≤ x^2 * Real.log p.n :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
  unfold planar
  rw [hstep,hx2,Real.sqrt_sq hx0.le]
  change 8*p.n*x + 16*p.n*x^2 * (4*logTerm p + Real.log (p.n*x^2+8*p.n*x^2)+20)/(p.n*x^2)
    + 33*x^2*Real.log (1+(p.n : ℝ)) + 1 ≤ 128*(p.n*x + x^2*Real.log p.n)
  have cancel (A : ℝ) : 16*p.n*x^2*A/(p.n*x^2) = 16*A := by field_simp
  rw [cancel]
  nlinarith only [hl,hL,mul_le_mul_of_nonneg_left hlg (sq_nonneg x),hc,
    mul_nonneg (sub_nonneg.mpr hx) hn0.le,mul_nonneg (sub_nonneg.mpr hn') hx0.le,hn']

lemma tuned_output (p : Params) (hd : (p.d : ℕ) = 2) (hn : 128 ≤ (p.n : ℕ))
    (hg : 0 < p.γ) (hR : 8*p.γ ≤ p.R) (z : Instance p)
    (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z.val q.2)
    (seed : (gd p (stepSize p)).Seed) (ξ : (k : ℕ) → O.Seed k) :
    Separates z.val (execute O (method p)
      (fun _ => ⌊128 * (p.n * (p.R/p.γ) + (p.R/p.γ)^2 * Real.log p.n)⌋₊) seed ξ) := by
  classical
  have hn0 := n_pos (p := p)
  have hη : 0 < stepSize p := by unfold stepSize; positivity
  obtain ⟨t,_,ht⟩ := first_separation z.val (by rwa [z.property.1]) hη
  have hex : ∃ t, Separates z.val ((step (stepSize p) z.val)^[t] 0) := ⟨t,ht⟩
  have hbudget := tuned_bound p hn hg hR
  have hK := Nat.le_floor ((planar_first p hd hg hη z hbudget.1
    (fun _ hr => Nat.find_min hex hr)).trans hbudget.2)
  change Separates z.val (execute O (gd p (stepSize p)) _ seed ξ)
  rw [execute_eq (η := stepSize p) z.val O hO,iterate_stable (Nat.find_spec hex) _ hK]
  exact Nat.find_spec hex

end LongTails.Proofs.PlanarSeparatorBudget
