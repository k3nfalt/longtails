import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticSignedInteraction.Execution

open Real LongTails.Proofs.SeparableLogisticIntervals

namespace LongTails.Proofs.SeparableLogisticSignedInteraction

private lemma binomial {n k:ℕ}{K:ℝ}(k0:0≤K)(cap:(k:ℝ)≤n*K):
    ((n+k).choose n:ℝ)≤(3*(1+K))^n:=by
  have size:((n+k:ℕ):ℝ)≤(1+K)*n:=by push_cast;linarith only [cap,mul_comm K (n:ℝ)]
  have a:=(Nat.choose_le_pow_div (α:=ℝ) n (n+k)).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) size n) (Nat.cast_nonneg _))
  rw [mul_pow,mul_div_assoc] at a
  have fact:=Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg _) n
  have ex:exp (n:ℝ)≤(3:ℝ)^n:=by
    rw [show (n:ℝ)=(n:ℝ)*1 by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  have paid:=a.trans (mul_le_mul_of_nonneg_left (fact.trans ex) (pow_nonneg (by linarith only [k0]) n))
  simpa only [mul_pow,mul_comm] using paid

lemma countOnBand {n:ℕ}{g m μ K:ℝ}(np:0<n)(gp:0<g)(mn:0≤μ)(k0:0≤K)
    (band:1/g^2≤8*(n:ℝ)^2)(precision:(level m (2*(n:ℝ)/g^2):ℝ)≤n*K):
    (calls n g m μ:ℝ)≤2+32*(n:ℝ)^3+
      ((2:ℝ)^17*(1+K)*(sqrt n+μ*n*(1+log n)))^n:=by
  let C:=10/g^2
  let U:=2*(n:ℝ)/g^2
  let A:=priceCap n g μ
  let Z:=sqrt n+μ*n*(1+log n)
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  have nr:0≤(n:ℝ):=Nat.cast_nonneg _
  have nl:0≤log n:=log_nonneg n1
  have sr:0≤sqrt (n:ℝ):=sqrt_nonneg _
  have sr1:1≤sqrt (n:ℝ):=by simpa using sqrt_le_sqrt n1
  have ln:0≤1+log n:=by linarith only [nl]
  have term:0≤μ*n*(1+log n):=mul_nonneg (mul_nonneg mn nr) ln
  have z1:1≤Z:=by dsimp only [Z];linarith only [sr1,term]
  have cc:C≤80*(n:ℝ)^2:=by dsimp only [C];linear_combination 10*band
  have cp:0≤C:=by dsimp only [C];positivity
  have rt:sqrt C≤9*n:=(sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [cc,sq_nonneg (n:ℝ)]⟩
  have pl:A≤80*(n:ℝ)*Z:=by
    dsimp only [A,priceCap,Z];rw [max_eq_right n1]
    change 2*sqrt C*sqrt n+μ*C*(1+log n)≤_
    have a:=mul_le_mul_of_nonneg_right rt sr
    have b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cc mn) ln
    nlinarith only [a,b,mul_nonneg nr sr]
  have ap:0≤A:=by
    change 0≤2*sqrt C*sqrt n+μ*C*(1+log (max 1 (n:ℝ)))
    rw [max_eq_right n1];exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg mn cp) ln)
  have ceil:=Nat.ceil_lt_add_one (mul_nonneg (show (0:ℝ)≤2 by norm_num) ap)
  have nz:1≤(n:ℝ)*Z:=one_le_mul_of_one_le_of_one_le n1 z1
  have price:((64*⌈2*A⌉₊:ℕ):ℝ)≤n*(11000*Z):=by
    push_cast;nlinarith only [ceil,pl,nz]
  have bids:=binomial (n:=n) (by nlinarith only [z1]:0≤11000*Z) price
  have levels:=binomial k0 precision
  have combo:=mul_le_mul levels bids (Nat.cast_nonneg _) (pow_nonneg (by linarith only [k0]) _)
  rw [←mul_pow] at combo
  have factor:3*(1+K)*(3*(1+11000*Z))≤(2:ℝ)^17*(1+K)*Z:=by
    have cmp:3*(3*(1+11000*Z))≤(2:ℝ)^17*Z:=by nlinarith only [z1]
    nlinarith only [mul_le_mul_of_nonneg_left cmp (show 0≤1+K by linarith only [k0])]
  have combos:=combo.trans (pow_le_pow_left₀ (by positivity) factor n)
  have up:2*U≤32*(n:ℝ)^3:=by
    change 2*(2*(n:ℝ)/g^2)≤_
    linear_combination 4*(n:ℝ)*band
  have initial:=Nat.ceil_lt_add_one (show 0≤2*U by dsimp only [U];positivity)
  change ((⌈2*U⌉₊+(n+level m U).choose n*(n+64*⌈2*A⌉₊).choose n+1:ℕ):ℝ)≤_
  push_cast
  change (((n+level m U).choose n:ℕ):ℝ)*((n+64*⌈2*A⌉₊).choose n:ℝ)≤((2:ℝ)^17*(1+K)*Z)^n at combos
  change (⌈2*U⌉₊:ℝ)+_+1≤2+32*(n:ℝ)^3+((2:ℝ)^17*(1+K)*Z)^n
  linarith only [initial,up,combos]

end LongTails.Proofs.SeparableLogisticSignedInteraction
