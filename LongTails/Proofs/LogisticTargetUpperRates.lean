import LongTails.Proofs.LogisticWordVisitChoice

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.LogisticTargetMisses

namespace LongTails.Proofs.LogisticTargetLoss

private lemma add_le_exp {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : log (2*a) ≤ K) (h' : log (2*b) ≤ K) : a + b ≤ exp K := by
  linarith only [(log_le_iff_le_exp (by positivity)).mp h, (log_le_iff_le_exp (by positivity)).mp h']

lemma rank_rate {n κ L : ℝ} (hn : 5 ≤ n) (hc : 64 ≤ κ) (hl : 1 ≤ L) :
    let B := 2+L/κ
    let R := κ*log B
    5*n*κ + (4+8*L/κ)^(κ+1) ≤ exp (8*(log n + R)) ∧
      (n ≤ 2^91*L → 5*n*κ + (4+8*L/κ)^(κ+1) ≤ exp (16*R)) := by
  intro B R
  have np : 0 < n := by linarith
  have kp : 0 < κ := by linarith
  have lp : 0 < L := by linarith
  have b : 2 ≤ B := le_add_of_nonneg_right (by positivity)
  have bp : 0 < B := by linarith
  have lb := log_le_log (by norm_num) b
  have nn : 0 ≤ log n := log_nonneg (by linarith)
  have kl := log_le_sub_one_of_pos kp
  have big : 64*log B ≤ R := mul_le_mul_of_nonneg_right hc (log_nonneg (by linarith))
  have mass : κ ≤ 2*R := by
    have h : 1/2 ≤ log B := by linarith only [lb,log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left h kp.le]
  have count : 5*n*κ + (4+8*L/κ)^(κ+1) ≤ exp (log n + 8*R) := by
    apply add_le_exp (by positivity) (by positivity)
    · rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) kp.ne',
        log_mul (by norm_num) np.ne']
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),kl,hc,mass,log_two_lt_d9]
    · have h : 4+8*L/κ ≤ 2^3*B := by unfold B; ring_nf; norm_num
      have a := log_le_log (by positivity) h
      rw [log_mul (by positivity) bp.ne',log_pow] at a
      push_cast at a
      have l : log (4+8*L/κ) ≤ 4*log B := by linarith only [a,lb]
      rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity)]
      nlinarith only [nn,big,lb,mass,hc,mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ κ+1)]
  refine ⟨count.trans (exp_le_exp.mpr (by linarith only [nn])), fun ng => count.trans (exp_le_exp.mpr ?_)⟩
  have h : n ≤ 2^91*(κ*B) := by
    apply ng.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show B = 2+L/κ from rfl,mul_add,mul_div_cancel₀ _ kp.ne']
    linarith
  have a := log_le_log np h
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul kp.ne' bp.ne'] at a
  push_cast at a
  linarith only [a,kl,lb,big,mass,hc]

private lemma binomial_rate {a d : ℕ} {n B : ℝ} (b : 2 ≤ B)
    (dn : (d:ℝ) ≤ n) (size : ((a+d:ℕ):ℝ) ≤ n*(64*B)) :
    ((a+d).choose d:ℝ) ≤ exp (9*(n*log B)) := by
  let Z := 64*B
  have z : 0 < Z := by unfold Z; linarith
  have np := (Nat.cast_nonneg d).trans dn
  have term : (1/Z)^d*((a+d).choose d:ℝ) ≤ (1/Z+1)^(a+d) := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using (Finset.single_le_sum
      (f:=fun i => (1/Z)^i*1^(a+d-i)*((a+d).choose i:ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (show d < a+d+1 by omega)))
  have sum : (1/Z+1)^(a+d) ≤ exp n := calc
    _ ≤ exp (1/Z)^(a+d) := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ ≤ exp n := by
      rw [← exp_nat_mul,exp_le_exp,← mul_div_assoc,mul_one,div_le_iff₀ z]
      exact size
  have cost : ((a+d).choose d:ℝ) ≤ Z^d*exp n := by
    have h := term.trans sum
    rwa [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  refine cost.trans ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow]
  have a := log_le_log (by norm_num) b
  have m : 1 ≤ 2*log B := by linarith only [a,log_two_gt_d9]
  have up : log Z ≤ 7*log B := by
    rw [show Z = 2^6*B by unfold Z; norm_num,log_mul (by positivity) (by linarith),log_pow]
    push_cast
    linarith only [a]
  nlinarith only [mul_le_mul dn up (log_nonneg (show 1 ≤ Z by unfold Z; linarith)) np,
    mul_le_mul_of_nonneg_left m np]

private lemma visit_levels {ε κ : ℝ} (ep : 0 < ε) (hc : 64 ≤ κ)
    (hl : 1 ≤ log (1/sqrt ε)) (kh : κ ≤ 1/sqrt ε) :
    let L := log (1/sqrt ε)
    let K := ⌊log (4*κ/ε)/log 2⌋₊+1
    (K:ℝ) ≤ 16*L := by
  intro L K
  have kp : 0 < κ := by linarith
  have k := log_le_log kp kh
  have k0 := log_nonneg (show 1 ≤ κ by linarith)
  have a : log (4*κ/ε) = 2*log 2 + log κ + 2*L := by
    rw [log_div (by positivity) ep.ne',log_mul (by norm_num) kp.ne',
        show (4:ℝ) = 2^2 by norm_num,log_pow]
    unfold L
    rw [log_div (by norm_num) (by positivity),log_one,log_sqrt ep.le]
    push_cast
    ring
  have pos : 0 < log 2 := by linarith only [log_two_gt_d9]
  have up : log (4*κ/ε) ≤ 5*L := by linarith only [a,hl,k,log_two_lt_d9]
  have lo : 0 ≤ log (4*κ/ε) := by linarith only [a,hl,k0,log_two_gt_d9]
  have bound : log (4*κ/ε)/log 2 ≤ 10*L := by
    apply (div_le_iff₀ pos).mpr
    nlinarith only [hl,up,log_two_gt_d9]
  unfold K
  push_cast
  linarith only [hl,Nat.floor_le (div_nonneg lo pos.le),bound]

private lemma visit_scale {n κ L : ℝ} {K : ℕ} (hn : 5 ≤ n) (hc : 64 ≤ κ)
    (hl : 1 ≤ L) (hk : (K:ℝ) ≤ 16*L) {d : ℕ} (hd : (d:ℝ) = 2*n) :
    4*n*κ+2 + ((K+⌊20*κ⌋₊+d).choose d:ℝ) ≤ exp (32*(n*log (2+(κ+L)/n))) := by
  let B := 2+(κ+L)/n
  let W := n*log B
  have np : 0 < n := by linarith
  have kp : 0 < κ := by linarith
  have lp : 0 < L := by linarith
  have b : 2 ≤ B := le_add_of_nonneg_right (by positivity)
  have bp : 0 < B := by linarith
  have a := log_le_log (by norm_num) b
  have low : n ≤ 2*W := by nlinarith only [np, a, log_two_gt_d9]
  have big : 5*log B ≤ W := mul_le_mul_of_nonneg_right hn (log_nonneg (by linarith))
  have tot : n*B = 2*n+κ+L := by unfold B; field_simp; ring
  have sz : ((K+⌊20*κ⌋₊+d:ℕ):ℝ) ≤ 2*n*(64*B) := by
    rw [Nat.cast_add,Nat.cast_add,hd]
    linarith only [hk,tot,hn,hc,hl,Nat.floor_le (by positivity : 0 ≤ 20*κ)]
  have c := binomial_rate b hd.le sz
  have pp : 0 < ((K+⌊20*κ⌋₊+d).choose d:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)
  apply add_le_exp (by positivity) pp
  · have k := log_le_log kp (show κ ≤ n*B by linarith)
    rw [log_mul np.ne' bp.ne'] at k
    have h : 2*(4*n*κ+2) ≤ 2^4*(n*κ) := by nlinarith only [hn,hc]
    refine (log_le_log (by positivity) h).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul np.ne' kp.ne']
    push_cast
    linarith only [hn,low,big,log_le_sub_one_of_pos np,k,log_two_lt_d9]
  · rw [log_mul (by norm_num) pp.ne']
    linarith only [hn,low,log_two_lt_d9,(log_le_iff_le_exp pp).mpr c]

lemma visits_rate {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (kh : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let n := (p.n:ℝ)
    let κ := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let L := log H
    min (visitCount p) ⌈2144*κ*H⌉₊ ≤ ⌈exp (32*min L (n*log (2+(κ+L)/n)))⌉₊ := by
  intro n κ H L
  have ep := hp.2.2.1
  have hn : 5 ≤ n := by unfold n; exact_mod_cast hp.1
  have hc : 64 ≤ κ := hp.2.1
  have hl : 1 ≤ L := (precision ep hp.1 fine).1
  have kp : 0 < κ := by linarith
  have hh : 0 < H := by unfold H; positivity
  let B := 2+(κ+L)/n
  rcases le_total L (n*log B) with h | h
  · rw [min_eq_left h]
    refine (min_le_right ..).trans (Nat.ceil_mono ((log_le_iff_le_exp (by positivity)).mp ?_))
    rw [log_mul (by positivity) hh.ne', log_mul (by norm_num) kp.ne']
    have c := log_le_log (by norm_num : (0:ℝ) < 2144) (by norm_num : (2144:ℝ) ≤ 2^12)
    rw [log_pow] at c
    push_cast at c
    linarith only [c,log_two_lt_d9,hl,log_le_log kp kh.le]
  rw [min_eq_right h]
  refine (min_le_left ..).trans (Nat.cast_le (α:=ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _)))
  let K := ⌊log (4*κ/p.ε)/log 2⌋₊+1
  let d := 2*(p.n:ℕ)
  have hd : (d:ℝ) = 2*n := by unfold d n; push_cast; rfl
  change ((⌈4*n*κ⌉₊+(K+⌊20*κ⌋₊+d).choose d+1:ℕ):ℝ) ≤ _
  push_cast
  linarith only [visit_scale hn hc hl (visit_levels ep hc hl kh.le) hd,
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*n*κ)]

end LongTails.Proofs.LogisticTargetLoss
