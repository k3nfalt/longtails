import LongTails.Proofs.SeparableLogisticPositiveSupport.Execution
import LongTails.Proofs.SeparableLogisticObtuseRates.Comparison

open Real
open LongTails.Proofs.SeparableLogisticObtuseRates
open LongTails.Proofs.SeparableLogisticObtuseRates.AdaptiveData
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
lemma sectorOnBand {n k:ℕ} {g m K:ℝ} (np:3 ≤ n) (sparse:2*k ≤ n) (gp:0 < g) (gu:g ≤ 1)
    (band:1/g^2 ≤ 8*(n:ℝ)^2) (k0:0 ≤ K)
    (precision:CreditDyadicTree.logMass (2*n/g^2) m ≤ (n:ℝ)*K):
    ((⌊sectorCount n k g m⌋₊+1:ℕ):ℝ) ≤ 1+32*(n:ℝ)^3+
      ((2:ℝ)^12*(n:ℝ)^5)^k *((2:ℝ)^25*(1+log n)^2*(1+K)*sqrt n)^n:=by
  let C:=1/g^2
  let S:=2*(n:ℝ)/g^2
  let L:=CreditDyadicTree.logMass S m
  have nr:3 ≤ (n:ℝ):=by exact_mod_cast np
  have n0:0 < (n:ℝ):=by linarith
  have n1:1 ≤ (n:ℝ):=by linarith
  have cp:1 ≤ C:=(one_le_div (sq_pos_of_pos gp)).mpr (pow_le_one₀ gp.le gu)
  let J:ℝ:=levels (((k:ℝ)+1)*(2/g^2))
  let W:=sectorWidth n k g
  let v:=1+log (n:ℝ)
  have ln:0 ≤ log (n:ℝ):=log_nonneg n1
  have ln':0 ≤ L:=le_max_left ..
  have kpos:0 < ((n-k:ℕ):ℝ):=by exact_mod_cast (show 0 < n-k by omega)
  have kt: (n:ℝ) ≤ 2*((n-k:ℕ):ℝ):=by exact_mod_cast (show n ≤ 2*(n-k) by omega)
  have ku:((k:ℝ)+1) ≤ 2*n:=by exact_mod_cast (show k+1 ≤ 2*n by omega)
  have cθ:((k:ℝ)+1)*(2/g^2) ≤ 32*(n:ℝ)^3:=by
    have eq:2/g^2=2*(1/g^2):=by ring
    rw [eq,mul_left_comm,mul_comm _ (1/g^2)]
    have sm:=mul_le_mul ku band (zero_le_one.trans cp) (by positivity)
    nlinarith only [sm]
  have band':((k:ℝ)+1)*(2/g^2) ≤ 8*((4*n^2:ℕ):ℝ)^2:=by
    push_cast
    have add4:(n:ℝ)^3 ≤ (n:ℝ)^4:=pow_le_pow_right₀ n1 (by norm_num)
    nlinarith only [cθ,add4,pow_nonneg n0.le 4]
  have up:1 ≤ ((k:ℝ)+1)*(2/g^2):=one_le_mul_of_one_le_of_one_le
    (by linarith only [Nat.cast_nonneg (α:=ℝ) k]) (cp.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
  have jraw:=levelsOnBand (show 0 < 4*n^2 by positivity) up band'
  have jp:J ≤ 24*v:=by
    dsimp only [J,v];push_cast at jraw;rw [log_mul (by norm_num) (by positivity),log_pow] at jraw
    have small:log 4 ≤ 2:=by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;nlinarith only [log_two_lt_d9]
    nlinarith only [jraw,small,ln]
  have depth:(logDepth n:ℝ) ≤ 8*v:=by
    have sh:=levelsOnBand (show 0 < n by omega) n1 (show (n:ℝ) ≤ 8*(n:ℝ)^2 by nlinarith only [mul_le_mul_of_nonneg_left n1 n0.le,n0.le])
    simpa only [logDepth,levels,Nat.floor_natCast,v] using sh
  have v1:1 ≤ v:=by dsimp only [v];linarith
  have vv:0 ≤ v:=zero_le_one.trans v1
  have c0:0 ≤ C:=zero_le_one.trans cp
  have roof:(3+2*((logDepth n:ℝ)+1)^2) ≤ 165*v^2:=by
    have a:((logDepth n:ℝ)+1)^2 ≤ (9*v)^2:=pow_le_pow_left₀ (by positivity) (by linarith only [v1,depth]) 2
    nlinarith only [a,one_le_pow₀ (n:=2) v1]
  have wn:W ≤ 64*v*sqrt n:=by
    apply (sqrt_le_iff).mpr;refine ⟨by positivity, (div_le_iff₀ kpos).mpr ?_⟩
    rw [mul_pow,sq_sqrt n0.le]
    have left:=mul_le_mul roof band c0 (by positivity)
    have bnd:=mul_le_mul_of_nonneg_left kt (mul_nonneg (sq_nonneg v) n0.le)
    nlinarith only [left,bnd,mul_nonneg (mul_nonneg (sq_nonneg v) n0.le) kpos.le]
  have er:exp 3 ≤ 27:=by
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,exp_nat_mul]
    convert pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 3 using 1; norm_num
  have subt:((n:ℝ)+L)^n/n.factorial ≤ (3*(1+K))^n:=by
    have cap:(n:ℝ)+L ≤ (1+K)*n:=by linarith only [precision,mul_comm (n:ℝ) K]
    have a:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg n0.le ln') cap n) (Nat.cast_nonneg n.factorial)
    rw [mul_pow,mul_div_assoc] at a
    have b:=Real.pow_div_factorial_le_exp (n:ℝ) n0.le n
    have ex:exp (n:ℝ) ≤ (3:ℝ)^n:=by
      rw [show (n:ℝ)=(n:ℝ)*1 by ring,exp_nat_mul];exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    simpa only [mul_pow,mul_comm] using a.trans (mul_le_mul_of_nonneg_left (b.trans ex) (pow_nonneg (by linarith only [k0]) n))
  have w0:0 ≤ W:=sqrt_nonneg _
  have base:2*exp 3*W ≤ 3456*v*sqrt n:=by
    have fee:=mul_le_mul er wn w0 (by norm_num :0 ≤ (27:ℝ))
    nlinarith only [fee]
  have nroot:1  ≤  sqrt (n:ℝ):=by simpa using Real.sqrt_le_sqrt n1
  have bp:1 ≤ 3456*v*sqrt n:=one_le_mul_of_one_le_of_one_le (by linarith only [v1]) nroot
  have core: (2*exp 3*W)^(n-k) ≤ (3456*v*sqrt n)^n:=(pow_le_pow_left₀ (by positivity) base _).trans (pow_le_pow_right₀ bp (Nat.sub_le ..))
  have j0:0 ≤ J:=Nat.cast_nonneg _
  have jb:32*J ≤ 768*v:=by linarith only [jp]
  have old:(4/g)^2 * (2*((k:ℝ)+1)/g^2) ≤ 2^12*(n:ℝ)^5:=by
    have prod:=mul_le_mul band cθ (mul_nonneg (by positivity) (by positivity)) (by positivity)
    have id:(4/g)^2 * (2*((k:ℝ)+1)/g^2)=16*((1/g^2)*(((k:ℝ)+1)*(2/g^2))):=by ring
    rw [id];nlinarith only [prod]
  have oldpow:=pow_le_pow_left₀ (by positivity) old k
  have total:(sectorPrice n k g)*(((n:ℝ)+L)^n/n.factorial) ≤ ((2:ℝ)^12*(n:ℝ)^5)^k *((2:ℝ)^25*v^2*(1+K)*sqrt n)^n:=by
    have jpow:=pow_le_pow_left₀ (by positivity) jb n
    have mul4:=mul_le_mul (mul_le_mul (mul_le_mul jpow core (by positivity) (by positivity)) subt (by positivity) (by positivity)) oldpow (by positivity) (by positivity)
    have factor:768*v*(3456*v*sqrt n)*(3*(1+K)) ≤ (2:ℝ)^25*v^2*(1+K)*sqrt n:=by
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg v) (by linarith only [k0] :0 ≤ 1+K)) (sqrt_nonneg (n:ℝ))]
    rw [←mul_pow,←mul_pow] at mul4
    have cap4:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) factor n) (by positivity :0 ≤ ((2:ℝ)^12*(n:ℝ)^5)^k)
    apply le_trans _ (mul4.trans (cap4.trans_eq (mul_comm ..)))
    change (32*J)^n*(_*_*(2*((k:ℝ)+1)/g^2)^k)*_ ≤ _
    rw [pow_mul, mul_pow ((4/g)^2)];change (32*J)^n*((2*exp 3*W)^(n-k)*_*_)*_ ≤ _;ring_nf
    exact le_rfl
  have nS:C*2*n=S:=by dsimp only [C,S];ring
  have sc:2*S ≤ 32*(n:ℝ)^3:=by rw [←nS];nlinarith only [mul_le_mul_of_nonneg_right band n0.le]
  have pr:0 ≤ sectorPrice n k g:=by unfold sectorPrice;change 0 ≤ (32*J)^n*((2*exp 3*W)^(n-k)*(4/g)^(2*k)*_);positivity
  have nn:0 ≤ sectorCount n k g m:=by unfold sectorCount;positivity
  push_cast
  have fl:=Nat.floor_le nn
  change (⌊sectorCount n k g m⌋₊:ℝ) ≤ sectorPrice n k g*((n:ℝ)+L)^n/n.factorial+2*S at fl
  rw [mul_div_assoc] at fl
  change _  ≤  1+32*(n:ℝ)^3+ ((2:ℝ)^12*(n:ℝ)^5)^k *((2:ℝ)^25*v^2*(1+K)*sqrt n)^n
  linarith only [fl.trans (add_le_add total sc)]
end LongTails.Proofs.SeparableLogisticPositiveSupport
