import LongTails.Proofs.PowerMarginThreshold
import LongTails.Proofs.PowerMarginSchedule

open Real Finset MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginTuning

open PowerMarginJet PowerMarginMasked PowerMarginTube PowerMarginSchedule

variable {p : Params} {D L T a : ℝ} {n d l : ℕ}
set_option exponentiation.threshold 1024

structure Regime (p : Params) (n : ℕ) (a D L T : ℝ) : Prop extends Range p a where
  low : 1/2 ≤ p.β
  high : p.β < 1
  dim : D = p.d
  hl : L = log (8*D)
  ht : T = D^(1+p.β)/(p.κ*p.ε^p.β)^2
  hn : (n:ℝ) ≤ D^2/2^30
  hmin : T/2^119 < (n:ℝ)
  hmax : (n:ℝ) ≤ T*(a/p.ε)^2/(2^700*C^4*L^29)

namespace Regime

variable (H : Regime p n a D L T)
include H

lemma eps : 0 < p.ε := H.valid.2.2.2.2.2.2
lemma k : 0 < p.κ := H.valid.2.2.1
lemma b : 0 < p.β := H.valid.2.1.1
lemma pos : 0 < a := by linarith only [H.lower,H.eps]
lemma unit : 1 ≤ D := by rw [H.dim]; exact_mod_cast NeZero.pos p.d
lemma ambient : 0 < D := zero_lt_one.trans_le H.unit
lemma log : 1 ≤ L := by
  have hd := H.ambient
  rw [H.hl,le_log_iff_exp_le (by positivity)]
  linarith only [H.unit,exp_one_lt_d9]

lemma cost : 0 < T := by
  have := H.eps
  have := H.k
  have := H.ambient
  rw [H.ht]; positivity

lemma amplify : p.κ*a^p.β ≤ 1/2 := by
  have := H.pos
  exact le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow this.le (by linarith) H.b.le) H.k.le) H.signal

lemma scale : a/p.ε ≤ 1/(p.κ*p.ε^p.β)^2 := by
  have he := H.eps
  have hk := H.k
  have ha := H.pos
  have hu : 1 ≤ a/p.ε := (one_le_div he).mpr (by linarith only [H.lower,he])
  have hb : a/p.ε ≤ ((a/p.ε)^p.β)^2 := by
    rw [←rpow_mul_natCast (by positivity)]
    exact (rpow_one _).ge.trans (rpow_le_rpow_of_exponent_le hu (by push_cast; linarith only [H.low]))
  refine hb.trans ?_
  rw [div_rpow ha.le he.le,div_pow,mul_pow,← div_div]
  gcongr
  rw [le_div_iff₀ (by positivity),← mul_pow,mul_comm]
  exact pow_le_one₀ (by positivity) (by linarith only [H.amplify])

lemma bound : T ≤ 2^119*D^2 := by linarith only [H.hmin,H.hn]

lemma base : 1/(p.κ*p.ε^p.β)^2 ≤ T := by
  have := H.b
  rw [H.ht]
  exact div_le_div_of_nonneg_right (one_le_rpow H.unit (by positivity)) (sq_nonneg _)

end Regime

end LongTails.Proofs.PowerMarginTuning
