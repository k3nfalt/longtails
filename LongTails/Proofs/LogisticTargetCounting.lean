import LongTails.Proofs.LogisticTargetUpper
import LongTails.Proofs.LogisticTargetLower
import Mathlib.Data.Nat.Choose.Bounds

open Real
open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Proofs.LogisticTargetLoss

lemma middle_count {H c : ℝ} (hH : 0 < H) (hL : 1 ≤ log H) (gc : 2^91*log H ≤ c)
    (hc : 0 ≤ c) : ⌈2144*c*H⌉₊ ≤ ⌊exp (2*c+10)⌋₊ := by
  apply Nat.le_floor
  have he : H ≤ exp c := (exp_log hH) ▸ exp_le_exp.mpr (show log H ≤ c by linarith only [gc,hL])
  have ce : c ≤ exp c := by linarith only [add_one_le_exp c]
  have ce2 := mul_le_mul ce he hH.le (exp_pos _).le
  rw [← exp_add, ← two_mul] at ce2
  have a : 2145 ≤ exp (10:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (5/2:ℝ)) (by linarith only [exp_one_gt_d9] : 5/2 ≤ exp 1) 10
    rw [← exp_nat_mul] at h; norm_num at h ⊢; linarith
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by positivity)
  rw [exp_add]
  nlinarith only [ceil,ce2,one_le_exp (show 0 ≤ 2*c by positivity),
    mul_le_mul_of_nonneg_left a (exp_pos (2*c)).le]

lemma rank_count {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ))
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (hc : 64 ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    let B := 512*n*c*(1+L)
    (LongTails.Algorithms.SeparableLogisticBinomialRate.count p : ℝ) ≤ exp ((c+4)*log B) := by
  intro c n L B
  have n5' : 5 ≤ n := by dsimp only [n]; exact_mod_cast n5
  change 64 ≤ c at hc
  have l1 : 1 ≤ L := (precision ep n5 fine).1
  have cp : 0 < c := by linarith
  have np : 0 < n := by linarith
  have nc : n ≤ n*c := le_mul_of_one_le_right np.le (by linarith)
  have cn : c ≤ n*c := le_mul_of_one_le_left cp.le (by linarith)
  have bb : 512*(n*c) ≤ B := by dsimp [B]; nlinarith only [mul_nonneg (mul_nonneg np.le cp.le) (show 0 ≤ L by linarith)]
  have bl : 512*(1+L) ≤ B := by
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ n*c by linarith) (show 0 ≤ 1+L by linarith)]
  have b4 : 4 ≤ B := by linarith
  have b1 : 1 ≤ B := by linarith
  have inv : 1/p.ε = (1/sqrt p.ε)^2 := by rw [div_pow,one_pow,sq_sqrt ep.le]
  have hmax : max n (1/p.ε) = 1/p.ε := by
    apply max_eq_right
    rw [inv]
    change n < 1/sqrt p.ε at fine
    exact fine.le.trans (le_self_pow₀ (by linarith) (by decide))
  let d := ⌊c-1/(512*n*c)⌋₊-2
  let J := ⌊log (16*c)/log 2⌋₊+1
  let K := ⌊log (16*c*max n (1/p.ε))/log 2⌋₊+1
  have dc : (d:ℝ) ≤ c := by
    dsimp [d]
    have h : 1 ≤ c*(512*n*c) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith only [cn,hc])
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans ((Nat.floor_le
      (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr h))).trans (sub_le_self _ (by positivity)))
  have log2 : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have logc : log (16*c) ≤ 16*c := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have zc : 0 ≤ log (16*c) := log_nonneg (by linarith)
  have ld : log (16*c*max n (1/p.ε)) = log (16*c)+2*L := by
    rw [hmax, log_mul (by positivity) (by positivity), inv, log_pow, Nat.cast_ofNat]
  have jB : (J:ℝ) ≤ B := by
    dsimp [J]; push_cast
    have f := Nat.floor_le (div_nonneg zc (by positivity : 0 ≤ log 2))
    have h : log (16*c)/log 2 ≤ 32*c := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith only [logc,mul_le_mul_of_nonneg_right log2 cp.le])
    linarith only [f,h,bb,hc,cn]
  have kB : (K:ℝ) ≤ B := by
    dsimp [K]; push_cast; rw [ld]
    have f := Nat.floor_le (div_nonneg (by linarith only [zc,l1] : 0 ≤ log (16*c)+2*L) (by positivity : 0 ≤ log 2))
    have h : (log (16*c)+2*L)/log 2 ≤ 32*c+4*L := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith only [logc,mul_le_mul_of_nonneg_right log2 cp.le,
        mul_le_mul_of_nonneg_right log2 (show 0 ≤ L by linarith)])
    linarith only [f,h,bb,bl,hc,cn]
  have sum : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ):ℝ) ≤ B*B^d := by
    push_cast
    calc
      _ ≤ ∑ _i ∈ Finset.range (d+1), B^d := by
        apply Finset.sum_le_sum
        intro i hi
        exact (show (K.choose i:ℝ) ≤ (K:ℝ)^i by exact_mod_cast Nat.choose_le_pow K i).trans
          ((pow_le_pow_left₀ (by positivity) kB i).trans (pow_le_pow_right₀ b1 (by simpa using Finset.mem_range.mp hi)))
      _ ≤ _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
                  exact mul_le_mul_of_nonneg_right (by linarith only [dc,hc,cn,bb]) (by positivity)
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 16*n*c by positivity)
  change ((⌈16*n*c⌉₊+2*J*(∑ i ∈ Finset.range (d+1),K.choose i)+2 : ℕ):ℝ) ≤ _
  push_cast at sum ⊢
  have head : (⌈16*n*c⌉₊:ℝ)+2 ≤ B := by linarith only [ce,bb,cn,hc]
  have add := mul_le_mul jB sum (by positivity) (by positivity)
  have p1 : 1 ≤ B^d := one_le_pow₀ b1
  have major : (⌈16*n*c⌉₊:ℝ)+2*(J:ℝ)*(∑ i ∈ Finset.range (d+1),(K.choose i:ℝ))+2 ≤ B^(d+4) := by
    rw [pow_add]
    have b2 : 3*B^2 ≤ B^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ B^2 by nlinarith only [sq_nonneg (B-1),b4]) (sq_nonneg B)]
    nlinarith only [head,add,mul_le_mul_of_nonneg_left b2 (pow_nonneg (by linarith) d),
      mul_le_mul_of_nonneg_right p1 (sq_nonneg B),sq_nonneg (B-1),b4]
  apply major.trans
  rw [← rpow_natCast, rpow_def_of_pos (by linarith : 0 < B)]
  apply exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right dc (log_nonneg b1)]

lemma sample_count {p : Params} (ep : 0 < p.ε) (gp : 0 < p.γ) (rp : 0 < p.R)
    (n5 : 5 ≤ (p.n : ℕ)) (fine : (p.n : ℝ) < 1/sqrt p.ε) (hc : 64 ≤ (p.R/p.γ)^2) :
    let n : ℝ := p.n
    let c := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let g := p.γ/(2*p.R)
    let m := min (1/2) (n*p.ε/2)
    let B := 512*n*c*(1+L)
    (LongTails.Algorithms.SeparableLogisticLossGD.count g m n p.n : ℝ) ≤ exp ((2*n+4)*log B) := by
  intro n c L g m B
  have n5' : 5 ≤ n := by dsimp only [n]; exact_mod_cast n5
  change 64 ≤ c at hc
  have l1 : 1 ≤ L := (precision ep n5 fine).1
  have cp : 0 < c := by linarith
  have np : 0 < n := by linarith
  have cn : c ≤ n*c := le_mul_of_one_le_left cp.le (by linarith)
  have bb : 512*(n*c) ≤ B := by dsimp [B]; nlinarith only [mul_nonneg (mul_nonneg np.le cp.le) (show 0 ≤ L by linarith)]
  have bl : 512*(1+L) ≤ B := by
    dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ n*c by linarith) (show 0 ≤ 1+L by linarith)]
  have b4 : 4 ≤ B := by linarith
  have hs : p.ε*(1/sqrt p.ε)^2=1 := by rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
  have hpow : 1/sqrt p.ε ≤ (1/sqrt p.ε)^2 := le_self_pow₀ (by change n < _ at fine; linarith) (by decide)
  have mm : m = n*p.ε/2 := min_eq_right (by
    change n < 1/sqrt p.ε at fine
    nlinarith only [mul_le_mul_of_nonneg_left (fine.le.trans hpow) ep.le,hs])
  have g2 : g^2=1/(4*c) := by dsimp only [g,c]; field_simp; ring
  let A := 2*n/g^2
  let b := min (1/2) (g^2*n/4)
  let J := ⌊A/b⌋₊+1
  let K := ⌊log (A/m)/log (1+g^2/2)⌋₊+1
  have aa : A=8*n*c := by dsimp only [A]; rw [g2,div_div_eq_mul_div,div_one]; ring
  have bp : 0 < b := lt_min (by norm_num) (by dsimp [g]; positivity)
  have ap : 0 < A := by rw [aa]; positivity
  have jb : (J:ℝ) ≤ B^2 := by
    have f := Nat.floor_le (div_nonneg ap.le bp.le)
    suffices A/b ≤ B^2-1 by dsimp [J]; push_cast; linarith
    apply (div_le_iff₀ bp).mpr
    rw [aa]
    have bb' : 0 ≤ B^2-1 := by nlinarith only [b4,sq_nonneg (B-1)]
    dsimp only [b]; rw [mul_min_of_nonneg _ _ bb', g2]
    apply le_min
    · nlinarith only [bb,cn,hc,sq_nonneg (B-1)]
    · have bbig : (16*c)^2 ≤ B^2 := pow_le_pow_left₀ (by positivity) (by linarith only [cn,bb,cp]) 2
      have h : 128*c^2 ≤ B^2-1 := by nlinarith only [bbig,hc,sq_nonneg (c-1)]
      have e : (B^2-1)*(1/(4*c)*n/4) = (B^2-1)*n/(16*c) := by ring
      rw [e,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h np.le]
  have arg : A/m=16*c*(1/sqrt p.ε)^2 := by
    rw [aa,mm,div_pow,one_pow,sq_sqrt ep.le]; field_simp; norm_num
  have lg : log (A/m)=log (16*c)+2*L := by rw [arg,log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
  have zc : 0 ≤ log (16*c) := log_nonneg (by linarith)
  have lc := log_le_sub_one_of_pos (show 0 < 16*c by positivity)
  have la : log (A/m) ≤ B/2 := by linarith only [lg,lc,bb,bl,cn,hc]
  have lb : 0 < log (1+g^2/2) := by apply log_pos; have gg : 0 < g := div_pos gp (by positivity); linarith only [sq_pos_of_pos gg]
  have slope : 1 ≤ (8*c+1)*log (1+g^2/2) := by
    have zz : 1+g^2/2 = (8*c+1)/(8*c) := by rw [g2]; field_simp; ring
    have h := one_sub_inv_le_log_of_pos (show 0 < 1+g^2/2 by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ 8*c+1 by positivity))
    rw [zz]; field_simp; ring_nf; rfl
  have kb : ((K+1:ℕ):ℝ) ≤ B^2 := by
    have f := Nat.floor_le (div_nonneg (by linarith only [lg,zc,l1] : 0 ≤ log (A/m)) lb.le)
    have co : log (A/m)/log (1+g^2/2) ≤ B/2*(8*c+1) := by
      apply (div_le_iff₀ lb).mpr
      nlinarith only [la,mul_le_mul_of_nonneg_left slope (show 0 ≤ B by linarith)]
    have h : 8*c+1 ≤ B := by linarith only [bb,cn,hc]
    dsimp [K]; push_cast
    nlinarith only [f,co,mul_le_mul_of_nonneg_left h (show 0 ≤ B by linarith),b4,sq_nonneg (B-1)]
  let d := (p.n:ℕ)-2
  change ((1+J*(2*(K+1)^d):ℕ):ℝ) ≤ _
  have pb := pow_le_pow_left₀ (by positivity) kb d
  have bill := mul_le_mul jb pb (by positivity) (sq_nonneg B)
  have main : ((1+J*(2*(K+1)^d):ℕ):ℝ) ≤ B^(2*d+4) := by
    push_cast at bill ⊢
    rw [pow_add, pow_mul]
    have big : 2*B^2+1 ≤ B^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 4 ≤ B^2 by nlinarith only [sq_nonneg (B-1),b4]) (sq_nonneg B),
        sq_nonneg (B-1),b4]
    have pd : 1 ≤ (B^2)^d := one_le_pow₀ (by nlinarith only [sq_nonneg (B-1),b4])
    nlinarith only [bill,pd,mul_le_mul_of_nonneg_right big (pow_nonneg (sq_nonneg B) d)]
  apply main.trans
  rw [← rpow_natCast, rpow_def_of_pos (by linarith : 0 < B)]
  apply exp_le_exp.mpr
  have dn : (d:ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le ..)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right dn (log_nonneg (by linarith : 1 ≤ B))]

end LongTails.Proofs.LogisticTargetLoss
