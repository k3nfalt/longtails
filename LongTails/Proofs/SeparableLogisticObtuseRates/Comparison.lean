import LongTails.Proofs.SeparableLogisticObtuseRates.Execution

open Real
namespace LongTails.Proofs.SeparableLogisticObtuseRates.AdaptiveData

lemma levelsOnBand {C:ℝ} {n:ℕ} (np:0<n) (cp:1≤C) (band:C≤8*(n:ℝ)^2) :
    (levels C:ℝ)≤8*(1+log n):=by
  let k:=⌊C⌋₊.log2
  have pos:0<(n:ℝ):=by exact_mod_cast np
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  have floor:1≤⌊C⌋₊:=(Nat.one_le_floor_iff _).mpr cp
  have two:(2:ℝ)^k≤C:=by
    apply le_trans _ (Nat.floor_le (zero_le_one.trans cp))
    exact_mod_cast ((Nat.le_log2 (by omega :⌊C⌋₊≠0)).mp (show k≤⌊C⌋₊.log2 from le_rfl))
  have h:=Real.log_le_log (by positivity : 0<(2:ℝ)^k) (two.trans band)
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at h
  have eight:log 8=3*log 2:=by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num
  rw [eight] at h
  change ((k+1:ℕ):ℝ)≤_
  push_cast
  have kl:=mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg k)
  norm_num only [Nat.cast_ofNat] at h
  nlinarith only [kl,h,log_two_lt_d9,Real.log_nonneg n1]

lemma countOnBand {n:ℕ} {g m K:ℝ} (np:0<n) (gp:0<g) (gu:g≤1)
    (band:1/g^2≤8*(n:ℝ)^2) (k0:0≤K)
    (precision:CreditDyadicTree.logMass (2*n/g^2) m≤(n:ℝ)*K):
    (calls n g m:ℝ)≤1+32*(n:ℝ)^3+
      ((2:ℝ)^(14:ℕ)*(1+log n)*(1+K)*sqrt n)^n:=by
  let C:=1/g^2
  let S:=2*(n:ℝ)/g^2
  let L:=CreditDyadicTree.logMass S m
  have n0:0<(n:ℝ):=by exact_mod_cast np
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  have cp:1≤C:=(one_le_div (sq_pos_of_pos gp)).mpr (pow_le_one₀ gp.le gu)
  have jp:=levelsOnBand np cp band
  have ln:0≤log n:=log_nonneg n1
  have ln':0≤L:=le_max_left ..
  have sq:sqrt (C/n)≤3*sqrt n:=by
    have cc:C/n≤8*(n:ℝ):=(div_le_iff₀ n0).mpr (by nlinarith only [band])
    have a:=sq_sqrt (div_nonneg (zero_le_one.trans cp) n0.le)
    have b:=sq_sqrt n0.le
    nlinarith only [sq_nonneg (sqrt (C/n)-3*sqrt n),a,b,cc,sqrt_nonneg (C/n),sqrt_nonneg n,
      mul_nonneg (sqrt_nonneg (C/n)) (sqrt_nonneg (n:ℝ))]
  have er:exp 2≤9:=by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [sq_le_sq₀ (exp_pos 1).le (by norm_num : (0:ℝ)≤3) |>.mpr exp_one_lt_three.le]
  have main:16*(levels C:ℝ)*(exp 2*sqrt (C/n))≤4096*(1+log n)*sqrt n:=by
    have h:=mul_le_mul jp (mul_le_mul er sq (sqrt_nonneg _) (by norm_num)) (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (by positivity)
    nlinarith only [h,mul_nonneg (show 0≤1+log n by linarith only [ln]) (sqrt_nonneg (n:ℝ))]
  have subt:((n:ℝ)+L)^n/n.factorial≤(3*(1+K))^n:=by
    have cap:(n:ℝ)+L≤(1+K)*n:=by linarith only [precision,mul_comm (n:ℝ) K]
    have a:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg n0.le ln') cap n) (Nat.cast_nonneg n.factorial)
    rw [mul_pow,mul_div_assoc] at a
    have b:=Real.pow_div_factorial_le_exp (n:ℝ) n0.le n
    have ex:exp (n:ℝ)≤(3:ℝ)^n:=by
      rw [show (n:ℝ)=(n:ℝ)*1 by ring,exp_nat_mul];exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    simpa only [mul_pow,mul_comm] using a.trans (mul_le_mul_of_nonneg_left (b.trans ex) (pow_nonneg (by linarith only [k0]) n))
  have M:=(mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤16*(levels C:ℝ)*(exp 2*sqrt (C/n))) main n) subt
    (div_nonneg (pow_nonneg (add_nonneg n0.le ln') n) (Nat.cast_nonneg _)) (by positivity))
  rw [←mul_pow] at M
  have factor:(4096*(1+log n)*sqrt n)*(3*(1+K))≤(2:ℝ)^(14:ℕ)*(1+log n)*(1+K)*sqrt n:=by
    nlinarith only [mul_nonneg (mul_nonneg (show 0≤1+log n by linarith only [ln]) (show 0≤1+K by linarith only [k0])) (sqrt_nonneg (n:ℝ))]
  have scaled:2*S≤32*(n:ℝ)^3:=by
    have eq:S=2*n*C:=by dsimp only [S,C];ring
    rw [eq];nlinarith only [mul_le_mul_of_nonneg_left band n0.le]
  have paid:=M.trans (pow_le_pow_left₀ (by positivity) factor n)
  have sn:0≤S:=by dsimp only [S];positivity
  have nn:0 ≤ size n g m:=by
    change 0≤(16*(levels C:ℝ)*(exp 2*sqrt (C/n)))^n*((n:ℝ)+L)^n/n.factorial+2*S
    positivity
  have callsCap:((calls n g m):ℝ)≤⌊size n g m⌋₊+1:=by exact_mod_cast (min_le_right .. : calls n g m≤_)
  have fl:=Nat.floor_le nn
  change (⌊size n g m⌋₊:ℝ)≤(16*(levels C:ℝ)*(exp 2*sqrt (C/n)))^n*((n:ℝ)+L)^n/n.factorial+2*S at fl
  rw [mul_div_assoc] at fl
  let f:ℝ:=((2:ℝ)^(14:ℕ)*(1+log n)*(1+K)*sqrt n)^n
  calc
    ((calls n g m):ℝ) ≤ (⌊size n g m⌋₊:ℝ)+1 := callsCap
    _ ≤ (f+32*(n:ℝ)^3)+1 := add_le_add (fl.trans (add_le_add paid scaled)) (le_refl (1:ℝ))
    _ = 1+32*(n:ℝ)^3+f := by ring

end LongTails.Proofs.SeparableLogisticObtuseRates.AdaptiveData
