import LongTails.Proofs.PowerMarginPanelBeam

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

variable {n : ℕ} {M L D : ℝ}
set_option exponentiation.threshold 1400

namespace Beam

structure Field (p : Params) (a M L D : ℝ) (k n : ℕ) : Prop extends Beam p a where
  size : D = p.d
  depth : L = 2^20/p.β * log (8*D/(p.κ*a^p.β))
  pieces : M = min D ((a/p.ε)^2)
  lowerCall : D^(1+p.β)/(p.κ*p.ε^p.β)^2 / 2^119 < n
  upperCall : (n:ℝ) ≤ D^(1+p.β)*M/(2^1000*L^96*(p.κ*a^p.β)^2)
  rows : k = ⌊M/(2^660*L^82)⌋₊

end Beam

end LongTails.Proofs.PowerMarginPanel
open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

variable {n : ℕ} {M L D : ℝ}
set_option exponentiation.threshold 1400

namespace Beam

namespace Field

variable (F : Field p a M L D k n)

include F

lemma eps : 0 < p.ε := F.valid.2.2.2.2.2.2
lemma pos : 0 < a := by linarith only [F.lower,F.eps]
lemma signal_pos : 0 < p.κ := F.valid.2.2.1
lemma b : 0 < p.β := F.valid.2.1.1
lemma dim : 1 ≤ D := by rw [F.size]; exact_mod_cast NeZero.pos p.d
lemma dim_pos : 0 < D := zero_lt_one.trans_le F.dim

lemma factor : 0 < p.κ*a^p.β := mul_pos F.signal_pos (rpow_pos_of_pos F.pos _)

lemma at_most_one : p.κ*a^p.β ≤ 1 :=
  (mul_le_mul_of_nonneg_left (rpow_le_rpow F.pos.le
    (show a ≤ 6*a by linarith [F.pos]) F.b.le) F.signal_pos.le).trans
      (F.signal.trans (by norm_num))

lemma width : 8*D ≤ 8*D/(p.κ*a^p.β) := by
  rw [le_div_iff₀ F.factor]
  exact mul_le_of_le_one_right (by linarith [F.dim]) F.at_most_one

lemma depth_large : 2^20 ≤ L := by
  have hh : 1 ≤ log (8*D/(p.κ*a^p.β)) := by
    rw [le_log_iff_exp_le (by linarith [F.dim,F.width])]
    linarith [F.dim,F.width,exp_one_lt_d9]
  rw [F.depth]
  refine le_trans ?_ (le_mul_of_one_le_right (by have := F.b; positivity) hh)
  rw [le_div_iff₀ F.b]
  linarith [F.high]

lemma depth_one : 1 ≤ L := by linarith [F.depth_large]
lemma depth_pos : 0 < L := zero_lt_one.trans_le F.depth_one

lemma height : (8*D/(p.κ*a^p.β))^4 ≤ exp (p.β*L) := by
  have hw : 1 ≤ 8*D/(p.κ*a^p.β) := by linarith [F.dim,F.width]
  have hb := F.b
  have hh := log_nonneg hw
  rw [F.depth,←mul_assoc,mul_div_cancel₀ _ hb.ne']
  refine le_trans ?_ (exp_le_exp.mpr (show ↑(4:ℕ)*log (8*D/(p.κ*a^p.β)) ≤
    2^20*log (8*D/(p.κ*a^p.β)) by push_cast; linarith))
  rw [exp_nat_mul,exp_log (by linarith)]

lemma high_exp : 8*D^2 ≤ exp L := by
  have hh : 1 ≤ 8*D/(p.κ*a^p.β) := by linarith [F.width,F.dim]
  have ht := pow_le_pow_left₀ (show 0 ≤ 8*D by linarith [F.dim]) F.width 2
  refine le_trans ?_ (F.height.trans (exp_le_exp.mpr
    (mul_le_of_le_one_left F.depth_pos.le (by linarith [F.high]))))
  exact (le_trans (by nlinarith [sq_nonneg D]) ht).trans (pow_le_pow_right₀ hh (by decide))

lemma tape : 8*(n:ℝ) ≤ exp (p.β*L) := by
  have hl := F.depth_pos
  have hf := F.factor
  have hd := F.dim_pos
  have hm : M ≤ D := F.pieces.trans_le (min_le_left _ _)
  have h : D^(1+p.β) ≤ D^2 := by
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le F.dim (by push_cast; linarith [F.high])
  have h₁ : 8*n*(p.κ*a^p.β)^2 ≤ D^3 := by
    have hx := (le_div_iff₀ (by positivity)).mp F.upperCall
    have hy := mul_le_mul h hm (show 0 ≤ M by rw [F.pieces]; exact le_min hd.le (sq_nonneg _)) (sq_nonneg D)
    have hv : 8 ≤ 2^1000*L^96 := by linarith only [one_le_pow₀ F.depth_one (n:=96)]
    linarith only [hx,hy,mul_le_mul_of_nonneg_right hv (show 0 ≤ n*(p.κ*a^p.β)^2 by positivity)]
  refine le_trans ?_ F.height
  rw [div_pow,le_div_iff₀ (by positivity)]
  have h₂ := pow_le_one₀ hf.le F.at_most_one (n:=2)
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (p.κ*a^p.β)),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ D^3 by positivity),
    pow_le_pow_right₀ F.dim (show 3 ≤ 4 by decide),show 0 ≤ D^4 by positivity]

lemma tail : 2^20*n*exp (-L) ≤ 1 := by
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  have hh : 2^20 ≤ exp ((1-p.β)*L) := by
    have hu := add_one_le_exp ((1-p.β)*L/2)
    rw [show (1-p.β)*L = (1-p.β)*L/2+(1-p.β)*L/2 by ring,exp_add]
    nlinarith [mul_le_mul_of_nonneg_right F.high F.depth_pos.le,F.depth_large]
  have ht := mul_le_mul hh F.tape (by positivity) (exp_pos _).le
  rw [←exp_add,show (1-p.β)*L+p.β*L=L by ring] at ht
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end Field

end Beam

end LongTails.Proofs.PowerMarginPanel
