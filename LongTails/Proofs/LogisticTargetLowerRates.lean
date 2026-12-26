import LongTails.Proofs.LogisticWordPairScale

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.LogisticWord

namespace LongTails.Proofs.LogisticTargetLoss

open TunedSeparatorDynamics SeparableLogisticRareHorizon in
lemma first_miss {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ 1) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨hn,hc,ep,_,gp,gr⟩ := hp
  have rp := gp.trans_le gr
  have np : 0 < (p.n:ℝ) := by positivity
  have n5 : 5 ≤ (p.n:ℝ) := by exact_mod_cast hn
  have hg : p.γ/p.R ≤ 1/8 := by
    have h : 8 ≤ p.R/p.γ := le_of_sq_le_sq (by linarith only [hc]) (div_pos rp gp).le
    exact (div_le_iff₀ rp).mpr (by linarith only [(le_div_iff₀ gp).mp h])
  let k := ((p.n:ℕ)-1)/2
  let r := (p.n:ℕ)-2*k
  let m := (k:ℝ)/p.n
  let α := (r:ℝ)/p.n
  let g := p.γ/p.R
  let h := η*p.R^2
  let c := m*SeparableLogisticRareGeometry.slope g^2
  have hm : 1/3 ≤ m := by
    rw [show m = (k:ℝ)/p.n from rfl, div_le_div_iff₀ (by norm_num) np,one_mul,mul_comm]
    exact_mod_cast (show (p.n:ℕ) ≤ 3*k by omega)
  have am : α ≤ m := div_le_div_of_nonneg_right
    (by exact_mod_cast (show r ≤ k by omega)) np.le
  have ar : 1/(p.n:ℝ) ≤ α := div_le_div_of_nonneg_right
    (by exact_mod_cast (show 1 ≤ r by omega)) np.le
  have small : p.ε < α*log 2 := by
    have sq := (lt_div_iff₀ (sqrt_pos.mpr ep)).mp fine
    have u := pow_lt_pow_left₀ sq (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow, sq_sqrt ep.le, one_pow] at u
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right ar (by linarith only [log_two_gt_d9]))
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ np]
    nlinarith only [u, mul_le_mul_of_nonneg_right n5 (mul_pos ep np).le, log_two_gt_d9]
  obtain ⟨_,I,run⟩ := SeparableLogisticRareExecution.sample p (k:=k) (r:=r)
    (by omega) (by omega) (by omega) rp gp hg hm
  refine ⟨I,run η t ?_⟩
  intro j hj
  have rare : rareScore g h (path g c m α h j) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by unfold h; positivity)
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · norm_num [path]
    · norm_num [path, advance, axial, rareScore, sigmoid_zero]
      linarith only [am]
  have cost := softplus_anti rare
  norm_num [softplus] at cost
  have ma : 0 ≤ m := by linarith
  have aa : 0 ≤ α := by unfold α; positivity
  exact small.trans_le (le_add_of_nonneg_of_le
    (add_nonneg (mul_nonneg ma (softplus_nonneg _)) (mul_nonneg ma (softplus_nonneg _)))
    (mul_le_mul_of_nonneg_left cost aa))

private lemma repetitions {k t : ℕ} {L x : ℝ} (kp : 1 ≤ (k:ℝ)) (len : (k:ℝ) ≤ L/160)
    (kx : (k:ℝ) ≤ x) (cost : ⌊L/(80*(k:ℝ))⌋₊^k < t) :
    (k:ℝ)*log 2 ≤ log t ∧ (x ≤ 20*k → x*log (2+L/x) ≤ 160*log t) := by
  let r := ⌊L/(80*(k:ℝ))⌋₊
  change r^k < t at cost
  have ck : 0 < (k:ℝ) := by linarith
  have xp := ck.trans_le kx
  have lp : 0 < L := by linarith
  have hr : 2 ≤ r := Nat.le_floor (by
    rw [le_div_iff₀ (by positivity : 0 < 80*(k:ℝ))]
    push_cast; linarith)
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have one := log_le_log (by norm_num) rp
  have h := log_le_log (by positivity : 0 < (r:ℝ)^k)
    (by exact_mod_cast cost.le : (r:ℝ)^k ≤ t)
  rw [log_pow] at h
  refine ⟨(mul_le_mul_of_nonneg_left one ck.le).trans h,fun s => ?_⟩
  have up : L/(80*(k:ℝ)) < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have size : 2+L/x ≤ 2^7*(r:ℝ) := by
    rw [← le_sub_iff_add_le', div_le_iff₀ xp]
    nlinarith only [(div_lt_iff₀ (by positivity : 0 < 80*(k:ℝ))).mp up,
      mul_le_mul_of_nonneg_right kx (by positivity : 0 ≤ (r:ℝ)+1),mul_le_mul_of_nonneg_left rp xp.le,xp]
  have a := log_le_log (by positivity) size
  rw [log_mul (by positivity) (by positivity),log_pow] at a
  push_cast at a
  have lr : 0 ≤ log r := log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_left (show log (2+L/x) ≤ 8*log r by linarith only [one,a]) xp.le,
    mul_le_mul_of_nonneg_right s lr,h]

private lemma cycle_rate {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (hit : ¬ ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0))
    (ht : 2 ≤ (t:ℝ)) (long : 2400*log t < log (1/sqrt p.ε)) :
    let x := min (p.n:ℝ) ((p.R/p.γ)^2)
    let L := log (1/sqrt p.ε)
    x*log (2+L/x) ≤ 160*log t ∧
      ((p.R/p.γ)^2 ≤ 32*log t ∨ (((p.n:ℕ)/4:ℕ):ℝ)*log 2 ≤ log t) := by
  intro x L
  have big : 1600 ≤ L := by linarith only [long,log_le_log (by norm_num) ht,log_two_gt_d9]
  let d := (p.n:ℕ)/4
  let κ := (p.R/p.γ)^2
  let k := min d (min ⌊κ/10⌋₊ ⌊L/160⌋₊)
  have n5 := hp.1
  have hc : 64 ≤ κ := hp.2.1
  have kd : k ≤ d := min_le_left ..
  have kp : 1 ≤ k := le_min (by omega) (le_min
    (Nat.le_floor (by push_cast; linarith)) (Nat.le_floor (by push_cast; linarith)))
  have size : (k:ℝ) ≤ κ/10 := (Nat.cast_le.mpr
    ((min_le_right ..).trans (min_le_left ..))).trans (Nat.floor_le (by linarith))
  have len : (k:ℝ) ≤ L/160 := (Nat.cast_le.mpr
    ((min_le_right ..).trans (min_le_right ..))).trans (Nat.floor_le (by linarith))
  have cost := lt_of_not_ge (fun h => hit (uniform_hard hp fine kp big len
    (.inl ⟨by omega,by linarith only [size,hc]⟩) hη t h))
  have ki : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have kx : (k:ℝ) ≤ x := le_min (by exact_mod_cast (show k ≤ (p.n:ℕ) by omega)) (by linarith)
  obtain ⟨lg,rate⟩ := repetitions ki len kx cost
  have kl : (k:ℝ) ≤ 3/2*log t := by
    nlinarith only [lg,ki,log_two_gt_d9]
  by_cases done : k = d
  · have nx : (p.n:ℝ) ≤ 20*k := by exact_mod_cast (show (p.n:ℕ) ≤ 20*k by omega)
    exact ⟨rate ((min_le_left ..).trans nx), .inr (by rw [← show k = (p.n:ℕ)/4 from done]; exact lg)⟩
  have too : ¬ ⌊L/160⌋₊ ≤ k := by
    intro h
    linarith only [Nat.lt_floor_add_one (L/160),Nat.cast_le (α:=ℝ).mpr h,ki,kl,long]
  have h : ⌊κ/10⌋₊ ≤ k := by omega
  have ck : κ ≤ 20*k := by linarith only [Nat.lt_floor_add_one (κ/10),Nat.cast_le (α:=ℝ).mpr h,ki]
  exact ⟨rate ((min_le_right ..).trans ck),.inl (by linarith only [ck,ki,kl])⟩

private lemma at_least_two {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (hit : ¬ ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    2 ≤ (t:ℝ) := by
  have h : ¬ t ≤ 1 := fun h => hit (first_miss hp fine hη t h)
  exact_mod_cast (show 2 ≤ t by omega)

lemma size_rate {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (hit : ¬ ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    2 ≤ (t:ℝ) ∧ log ((p.n:ℝ)*((p.R/p.γ)^2)) ≤ 44*log t := by
  have ht := at_least_two hp fine hη hit
  have hlog := log_le_log (by norm_num) ht
  have tp : 0 < (t:ℝ) := by linarith
  have hc := hp.2.1
  have kp : 0 < (p.R/p.γ)^2 := by linarith
  have ⟨_,he,hm⟩ := precision hp.2.2.1 hp.1 fine
  have rare := lt_of_not_ge (fun h => hit (practical hp hη t h))
  rw [min_eq_left hm] at rare
  have ex := lt_of_not_ge (mt Nat.le_floor rare.not_ge)
  have half := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 - p.ε by linarith only [he,log_two_gt_d9])
    (show 0 ≤ (p.n:ℝ)*(p.R/p.γ)^2 by positivity)
  have h := log_le_log (by positivity) (show (p.n:ℝ)*(p.R/p.γ)^2 ≤ 2^43*t by linarith only [ex,half])
  rw [log_mul (by positivity) tp.ne',log_pow] at h
  push_cast at h
  exact ⟨ht,by linarith only [h,hlog]⟩

lemma word_rate {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (hit : ¬ ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0))
    {x : ℝ} (hx : x = min (p.n:ℝ) ((p.R/p.γ)^2)) (gate : x ≤ 2^91*log (1/sqrt p.ε)) :
    let L := log (1/sqrt p.ε)
    2 ≤ (t:ℝ) ∧ log p.n + x*log (2+L/x) ≤ 2^104*log t := by
  intro L
  have ⟨ht,total⟩ := size_rate hp fine hη hit
  have hlog := log_le_log (by norm_num) ht
  have np : 0 < (p.n:ℝ) := by positivity
  have hc := hp.2.1
  have hl := (precision hp.2.2.1 hp.1 fine).1
  have nlog := (log_le_log np (le_mul_of_one_le_right np.le
    (show 1 ≤ (p.R/p.γ)^2 by linarith only [hc]))).trans total
  refine ⟨ht,?_⟩
  rcases le_or_gt L (2400*log t) with h | h
  · have xp : 0 < x := by rw [hx]; exact lt_min np (by linarith only [hc])
    have lp : 0 < L := zero_lt_one.trans_le hl
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < 2+L/x by positivity)) xp.le
    rw [mul_sub,mul_add,mul_div_cancel₀ _ xp.ne'] at b
    linarith only [nlog,h,b,gate,hlog,log_two_gt_d9]
  · have a := (cycle_rate hp fine hη hit ht h).1
    rw [← hx] at a
    linarith only [nlog,a,hlog,log_two_gt_d9]

private lemma pair_scale {Y : ℝ} {d t : ℕ} (hy : 0 < Y) (base : (d:ℝ)*log 2 ≤ log t)
    (cost : 100 ≤ Y → ⌊Y/20⌋₊^d < t) :
    (d:ℝ)*log (2*Y) ≤ 8*log t := by
  by_cases h : 100 ≤ Y
  · let r := ⌊Y/20⌋₊
    have up : Y/20 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    have rp : 0 < (r:ℝ) := by linarith
    have a := log_le_log (by positivity) (show 2*Y ≤ 2^7*(r:ℝ) by linarith only [up,h])
    rw [log_mul (by positivity) rp.ne', log_pow] at a
    push_cast at a
    have b := log_le_log (by positivity : 0 < (r:ℝ)^d)
      (by exact_mod_cast (cost h).le : (r:ℝ)^d ≤ t)
    rw [log_pow] at b
    nlinarith only [base,b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) d)]
  · have a := log_le_log (by positivity) (show 2*Y ≤ 2^8 by linarith)
    rw [log_pow] at a
    push_cast at a
    nlinarith only [base,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) d)]

private lemma split_scale {n κ L : ℝ} {d : ℕ} (np : 0 < n) (nk : n ≤ κ) (lp : 0 < L)
    (nd : n ≤ 8*d) :
    let Y := min (κ/n) (exp (L/(150*d)))
    min L (n*log (2+(κ+L)/n)) ≤ n*log (2+L/n) + 150*d*log (2*Y) := by
  intro Y
  have dp : (0:ℝ) < d := by linarith
  have base : 0 ≤ n*log (2+L/n) :=
    mul_nonneg np.le (log_nonneg (by linarith only [div_pos lp np]))
  have kn : 1 ≤ κ/n := (le_div_iff₀ np).mpr (by simpa using nk)
  rcases le_total (κ/n) (exp (L/(150*d))) with h | h
  · rw [show Y = κ/n from min_eq_left h]
    have r : 1 ≤ 2*(κ/n) := by linarith
    have f : 2+(κ+L)/n ≤ (2+L/n)*(2*(κ/n)) := by
      rw [add_div]
      nlinarith only [kn,div_pos lp np,mul_le_mul_of_nonneg_right kn (div_pos lp np).le]
    have lf := log_le_log (by have := np.trans_le nk; positivity) f
    rw [log_mul (by positivity) (by linarith)] at lf
    refine (min_le_right ..).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left lf np.le,
      mul_le_mul_of_nonneg_right (by linarith : n ≤ 150*d) (log_nonneg r)]
  · rw [show Y = exp (L/(150*d)) from min_eq_right h]
    refine (min_le_left ..).trans (le_add_of_nonneg_of_le base ?_)
    rw [log_mul (by norm_num) (by positivity),log_exp,mul_add,
      mul_div_cancel₀ _ (by positivity : (150:ℝ)*d ≠ 0)]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (log_nonneg (by norm_num)))

lemma pair_rate {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (hit : ¬ ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0))
    (nk : (p.n:ℝ) ≤ (p.R/p.γ)^2) :
    let n := (p.n:ℝ)
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    2 ≤ (t:ℝ) ∧ min L (n*log (2+(κ+L)/n)) ≤ 2400*log t := by
  intro n κ L
  have ht := at_least_two hp fine hη hit
  let d := (p.n:ℕ)/4
  let Y := min (κ/n) (exp (L/(150*d)))
  have n5 := hp.1
  have np : 0 < n := by unfold n; positivity
  have kp : 0 < κ := np.trans_le nk
  have lp : 0 < L := zero_lt_one.trans_le (precision hp.2.2.1 n5 fine).1
  have yp : 0 < Y := by unfold Y; positivity
  have nd : n ≤ 8*d := by unfold n; exact_mod_cast (show (p.n:ℕ) ≤ 8*d by omega)
  have dn : 4*(d:ℝ) ≤ n := by unfold n; exact_mod_cast (show 4*d ≤ (p.n:ℕ) by omega)
  have lt := log_le_log (by norm_num) ht
  refine ⟨ht,?_⟩
  by_cases small : L ≤ 2400*log t
  · exact (min_le_left ..).trans small
  have big : 1600 ≤ L := by linarith only [small,lt,log_two_gt_d9]
  obtain ⟨word,cycle⟩ := cycle_rate hp fine hη hit ht (lt_of_not_ge small)
  rw [min_eq_left nk] at word
  have bound : (d:ℝ)*log (2*Y) ≤ 8*log t := by
    rcases cycle with h | h
    · have f : log (2*Y) ≤ κ/n := by
        rw [log_mul (by norm_num) yp.ne']
        have a : Y ≤ κ/n := min_le_left ..
        linarith only [a,log_le_sub_one_of_pos yp,log_two_lt_d9]
      have r := mul_le_mul_of_nonneg_right dn (div_pos kp np).le
      rw [mul_div_cancel₀ _ np.ne'] at r
      nlinarith only [h,r,
        mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) d)]
    · refine pair_scale yp h ?_
      exact fun hy => lt_of_not_ge (fun h => hit (alternating_hard hp fine big hη t hy h))
  have b := split_scale np nk lp nd
  linarith only [b,word,bound,lt,log_two_gt_d9]

lemma logarithmic_misses {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (hit : ¬ ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    let n := (p.n:ℝ)
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let A := κ*log (2+L/κ)
    let B := min L (n*log (2+(κ+L)/n))
    2 ≤ (t:ℝ) ∧ log (n*κ) + min A B ≤ 2500*log t := by
  intro n κ L A B
  obtain ⟨ht,total⟩ := size_rate hp fine hη hit
  have scale : min A B ≤ 2400*log t := by
    rcases le_total n κ with h | h
    · exact (min_le_right ..).trans (pair_rate hp fine hη hit h).2
    rcases le_or_gt L (2400*log t) with l | l
    · exact (min_le_right ..).trans ((min_le_left ..).trans l)
    have small := (cycle_rate hp fine hη hit ht l).1
    rw [min_eq_right h] at small
    exact (min_le_left ..).trans (small.trans (by linarith only [log_le_log (by norm_num) ht,log_two_gt_d9]))
  exact ⟨ht,by linarith only [total,scale,log_le_log (by norm_num) ht,log_two_gt_d9]⟩

lemma low_round {t : ℕ} {x : ℝ} (h : (t:ℝ) < 1/2^43*(1+x)) : t ≤ ⌊x/2^42⌋₊ := by
  by_cases z : t = 0
  · exact z.le.trans (Nat.zero_le _)
  have one : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  exact Nat.le_floor (by linarith only [h,one])

lemma product_round {t : ℕ} {A κ H : ℝ} (h : (t:ℝ) < 1/A*κ*H) :
    t ≤ ⌊κ*H/A⌋₊ :=
  Nat.le_floor (h.le.trans_eq (by ring))

lemma exp_round {t : ℕ} {x c : ℝ} (ht : 2 ≤ (t:ℝ)) (hc : 0 < c)
    (h : x ≤ c*log t) : exp (1/c*x) ≤ t := by
  apply (le_log_iff_exp_le (by linarith : 0 < (t:ℝ))).mp
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀' hc]
  exact h

end LongTails.Proofs.LogisticTargetLoss
