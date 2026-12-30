import LongTails.Proofs.LogisticWordVisitChoice

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.LogisticTargetMisses
open LongTails.Proofs.SeparableLogisticExecution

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

lemma visit_count_rate {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (kh : (p.R/p.γ)^2 ≤ 1/sqrt p.ε) :
    let n := (p.n:ℝ)
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    (visitCount p : ℝ) ≤ exp (32*(n*log (2+(κ+L)/n))) := by
  intro n κ L
  have ep := hp.2.2.1
  have hn : 5 ≤ n := by unfold n; exact_mod_cast hp.1
  have hc : 64 ≤ κ := hp.2.1
  have hl : 1 ≤ L := (precision ep hp.1 fine).1
  let K := ⌊log (4*κ/p.ε)/log 2⌋₊+1
  let d := 2*(p.n:ℕ)
  have hd : (d:ℝ) = 2*n := by unfold d n; push_cast; rfl
  change ((⌈4*n*κ⌉₊+(K+⌊20*κ⌋₊+d).choose d+1:ℕ):ℝ) ≤ _
  push_cast
  linarith only [visit_scale hn hc hl (visit_levels ep hc hl kh) hd,
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*n*κ)]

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
  exact (min_le_left ..).trans (Nat.cast_le (α:=ℝ) |>.mp
    ((visit_count_rate hp fine kh.le).trans (Nat.le_ceil _)))

lemma single_step {p : Params} (hp : spec.valid p) (I : Instance p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) (kh : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let n := (p.n:ℝ)
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let X := κ*log (2+L/κ)
    let Y := min L (n*log (2+(κ+L)/n))
    let T := if 2^91*L ≤ n then exp (12*(log n+X)) else if κ ≤ n then exp (24*X) else exp (68*Y)
    loss I.val ((stoppedStep I.val (1/(p.ε^7*p.R^2)))^[⌈T⌉₊] 0) ≤ p.ε := by
  intro n κ L X Y T
  have ⟨n5, hc, ep, eu, gp, _⟩ := hp
  have hR := LongTails.Proofs.LogisticTargetDistance.radius_pos I gp
  have hn : 5 ≤ n := by unfold n; exact_mod_cast n5
  have np : 0 < n := by linarith
  have kp : 0 < κ := by linarith
  have l1 : 1 ≤ L := (precision ep n5 fine).1
  have e1 := eu.trans (by linarith only [Real.log_two_lt_d9] : Real.log 2 < 1)
  have c1 : 1 ≤ κ := by linarith only [hc]
  have room : (p.n:ℝ)*p.ε/2 ≤ 1/2 := by
    have h := (lt_div_iff₀ (Real.sqrt_pos.mpr ep)).mp fine
    have sq := pow_le_pow_left₀ (by positivity) h.le 2
    rw [mul_pow,Real.sq_sqrt ep.le,one_pow] at sq
    have h1 : (1:ℝ) ≤ p.n := by linarith only [hn]
    nlinarith only [sq,mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p.n:ℕ)) ep.le)]
  have lε : log p.ε = -2*L := by
    simp only [L, one_div, log_inv, log_sqrt ep.le]; ring
  obtain ⟨h, hh⟩ : ∃ h, h = (1/sqrt p.ε)^14 := ⟨_, rfl⟩
  have hp' : 0 < h := by rw [hh]; positivity
  have lh : log h = 14*L := by rw [hh, Real.log_pow]; push_cast; rfl
  have H1 : 1 ≤ 1/sqrt p.ε := by
    by_contra! c
    have := log_nonpos (by positivity) c.le
    linarith only [this, l1]
  have eh : 1/(p.ε^7*p.R^2) = h/p.R^2 := by
    have e : sqrt p.ε^14 = p.ε^7 := by
      rw [show 14 = 2*7 by rfl, pow_mul, Real.sq_sqrt ep.le]
    rw [hh, div_pow, one_pow, e]
    field_simp
  rw [eh]
  obtain ⟨j, hj, good⟩ := LongTails.Proofs.LogisticTargetDistance.descent I gp ep
    (by linarith only [hn]) (fine.le.trans (le_self_pow₀ H1 (by norm_num : (14:ℕ) ≠ 0)))
    (le_self_pow₀ H1 (by norm_num : (14:ℕ) ≠ 0))
  rw [← hh] at hj good
  have desc := stopped_reaches _ _ hj good
  have far {a : ℝ} (ha : log (2144*κ*h) ≤ a) :
      loss I.val ((stoppedStep I.val (h/p.R^2))^[⌈exp a⌉₊] 0) ≤ p.ε :=
    later I.val _ (Nat.ceil_mono ((log_le_iff_le_exp (by positivity)).mp ha)) desc
  have near {N : ℕ} {j : ℕ} (hj : j ≤ N)
      (hit : loss I.val ((step I.val (h/p.R^2))^[j] 0) ≤ p.ε) {a : ℝ} (ha : (N:ℝ) ≤ a) :
      loss I.val ((stoppedStep I.val (h/p.R^2))^[⌈a⌉₊] 0) ≤ p.ε :=
    stopped_reaches _ _ (hj.trans (Nat.cast_le.mp (ha.trans (Nat.le_ceil a)))) hit
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have pw {k : ℕ} {x : ℝ} (e : x = 2^k) : log x = k*log 2 := by rw [e, Real.log_pow]
  have big : log (2144*κ*h) ≤ 12*log 2 + log κ + 14*L := by
    rw [log_mul (by positivity) hp'.ne', log_mul (by norm_num) kp.ne', lh]
    have := log_le_log (by norm_num : (0:ℝ) < 2144) (by norm_num : (2144:ℝ) ≤ 2^12)
    rw [pw (k:=12) rfl] at this; push_cast at this
    linarith only [this]
  have lk : log κ < L := log_lt_log kp kh
  have hX : κ*log 2 ≤ X := mul_le_mul_of_nonneg_left
    (log_le_log (by norm_num) (by unfold L; linarith only [div_nonneg (by linarith only [l1] : 0 ≤ L) kp.le])) kp.le
  have kX : log κ ≤ X/8 := by
    have a : log (κ/64) ≤ κ/64 - 1 := log_le_sub_one_of_pos (by positivity)
    rw [log_div kp.ne' (by norm_num), pw (x:=64) (k:=6) (by norm_num)] at a
    push_cast at a
    nlinarith only [a, hX, l2, mul_nonneg (by linarith only [hc] : 0 ≤ κ-64)
      (by linarith only [l2] : 0 ≤ log 2/8-1/64)]
  have nl : 0 ≤ log n := log_nonneg (by linarith only [hn])
  have X44 : 64*log 2 ≤ X := le_trans (by nlinarith only [hc, l2]) hX
  have rank {Z : ℝ} (hN : (rankCount p : ℝ) ≤ exp Z) {a : ℝ} (hZ : Z ≤ a)
      (hf : 19*log 2 + 3/10*X + 7/5*Z ≤ a) :
      loss I.val ((stoppedStep I.val (h/p.R^2))^[⌈exp a⌉₊] 0) ≤ p.ε := by
    by_cases r : 32*κ*rankCount p/p.ε^2 ≤ h
    · obtain ⟨j, hj, hit⟩ := rank_hit_of I gp ep e1 room c1 r
      exact near hj hit (hN.trans (exp_le_exp.mpr hZ))
    · have N1 : (1:ℝ) ≤ rankCount p := by
        exact_mod_cast (show 1 ≤ rankCount p from Nat.le_add_left 1 _)
      have q := log_lt_log hp' (lt_of_not_ge r)
      rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by norm_num) kp.ne', Real.log_pow p.ε 2, lε, lh, pw (x:=32) (k:=5) (by norm_num)] at q
      push_cast at q
      have lN := (log_le_iff_le_exp (by positivity)).mpr hN
      apply far
      linarith only [big, q, lN, kX, hf]
  dsimp only [T]
  split_ifs with g k
  · have c := rank_count ep n5 fine hc
    obtain ⟨many, -⟩ := rank_rate hn hc l1
    exact rank (c.trans many) (by linarith only [nl, X44, l2]) (by linarith only [nl, X44, l2])
  · have c := rank_count ep n5 fine hc
    obtain ⟨-, few'⟩ := rank_rate hn hc l1
    exact rank (c.trans (few' (le_of_not_ge g))) (by linarith only [X44, l2])
      (by linarith only [X44, l2])
  · have kn : n < κ := lt_of_not_ge k
    let B := 2+(κ+L)/n
    have b2 : log 2 ≤ log B := log_le_log (by norm_num)
      (le_add_of_nonneg_right (div_nonneg (by linarith only [kp, l1]) np.le))
    have W5 : 5*log 2 ≤ n*log B := by nlinarith only [hn, b2, l2]
    rcases le_total L (n*log B) with hl | hl
    · rw [show Y = L from min_eq_left hl]
      apply far
      linarith only [big, lk, l1, l2']
    rw [show Y = n*log B from min_eq_right hl]
    have hV := visit_count_rate hp fine kh.le
    have V1 : (1:ℝ) ≤ visitCount p := by
      exact_mod_cast (show 1 ≤ visitCount p from Nat.le_add_left 1 _)
    by_cases v : 256*κ^3*visitCount p/p.ε^3 ≤ h
    · obtain ⟨j, hj, hit⟩ := visit_hit_of I gp ep e1 room c1 v
      exact near hj hit (hV.trans (exp_le_exp.mpr (by linarith only [W5, l2])))
    have q := log_lt_log hp' (lt_of_not_ge v)
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), Real.log_pow κ 3, Real.log_pow p.ε 3, lε, lh,
      pw (x:=256) (k:=8) (by norm_num)] at q
    push_cast at q
    have lV : log (visitCount p) ≤ 32*(n*log B) := (log_le_iff_le_exp (by positivity)).mpr hV
    have kW : log κ ≤ n*log B := by
      have kb : κ ≤ n*B := by unfold B; field_simp; linarith only [l1, np]
      have a := log_le_log kp kb
      have Bp : 0 < B := by
        unfold B; linarith only [div_nonneg (by linarith only [kp, l1] : 0 ≤ κ+L) np.le]
      rw [log_mul np.ne' Bp.ne'] at a
      have c : log (n/4) ≤ n/4 - 1 := log_le_sub_one_of_pos (by positivity)
      rw [log_div np.ne' (by norm_num), pw (x:=4) (k:=2) (by norm_num)] at c
      push_cast at c
      nlinarith only [a, c, l2, mul_nonneg (by linarith only [hn] : 0 ≤ n-1) (by linarith only [b2] : 0 ≤ log B-log 2),
        mul_nonneg (by linarith only [hn] : 0 ≤ n-5) (by linarith only [l2] : 0 ≤ log 2-1/4)]
    apply far
    linarith only [big, q, lV, kW, W5, l2]

end LongTails.Proofs.LogisticTargetLoss
