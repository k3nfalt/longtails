import LongTails.Proofs.SeparableLogisticRelayPadding
import LongTails.Proofs.SeparableLogisticHotPadding

namespace LongTails.Proofs.SeparableLogisticRelayJoin

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma hard {p : Params} (I : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<Real.log 2) (hn : 4≤(p.n:ℕ)) {c H η : ℝ} (norm : c=(p.R/p.γ)^2)
    (scale : p.ε*H^2=1) (fine : 2^514≤H) (large : 10^27*H≤c) (hp : 0<η)
    (T : ℕ) (price : let L:=Real.log (1/p.ε)
      let U:=min (Real.sqrt (c*H)) (min (c/(10^27*L)) (1/p.ε))
      T≤⌊U^2/Real.exp 38000⌋₊) :
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0) := by
  by_cases z : T=0
  · subst T;exact ⟨I, by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩
  let L:=Real.log (1/p.ε)
  let U:=min (Real.sqrt (c*H)) (min (c/(10^27*L)) (1/p.ε))
  have small : p.ε<1 := eu.trans (by linarith only [Real.log_two_lt_d9])
  have hnz : 0<H := (by positivity : (0:ℝ)<2^514).trans_le fine
  have cp : 0<c := lt_of_lt_of_le (by positivity : 0<10^27*H) large
  have ch : H≤c := by linarith only [large,hnz]
  have lp : 0<L := Real.log_pos ((one_lt_div ep).mpr small)
  have up : 0<U := lt_min (Real.sqrt_pos.mpr (mul_pos cp hnz)) (lt_min (by positivity) (one_div_pos.mpr ep))
  have ur : U≤Real.sqrt (c*H) := min_le_left ..
  have uc : U≤c := ur.trans ((Real.sqrt_le_left cp.le).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ch cp.le]))
  have u2 : U^2≤c*H := (pow_le_pow_left₀ up.le ur 2).trans_eq (Real.sq_sqrt (mul_nonneg cp.le hnz.le))
  have cap : (T:ℝ)≤U^2/Real.exp 38000 := (Nat.cast_le.mpr price).trans (Nat.floor_le (by positivity))
  by_cases cold : η*p.R^2≤c/10^26
  · apply SeparableLogisticRelayPadding.cold rp gp ep hn norm scale fine large hp cold T
    have ex : (10:ℝ)^15≤Real.exp 38000 := by
      have b:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 60
      rw [←Real.exp_nat_mul] at b
      norm_num only [Nat.cast_ofNat,mul_one] at b
      linarith only [b,Real.exp_le_exp.mpr (by norm_num : (60:ℝ)≤38000)]
    nlinarith only [(le_div_iff₀ (Real.exp_pos _)).mp cap,u2,
      mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg T (α:=ℝ))]
  have uL : U*(10^27*L)≤c := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_left ..) : U≤_)
  apply SeparableLogisticHotPadding.hard rp gp ep small hn up (uc.trans_eq norm)
    ((min_le_right ..).trans (min_le_right ..)) hp _ T (Nat.pos_of_ne_zero z) cap
  nlinarith only [lt_of_not_ge cold,uL,cp]

set_option exponentiation.threshold 1024 in
lemma window {p : Params} (I : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<Real.log 2) (hn : 4≤(p.n:ℕ)) {c H η : ℝ} (norm : c=(p.R/p.γ)^2)
    (scale : p.ε*H^2=1) (fine : 2^514≤H) (low : H*(10^27*Real.log (1/p.ε))^2≤c)
    (high : c≤H^3) (hp : 0<η) (T : ℕ) (price : T≤⌊c*H/Real.exp 38000⌋₊) :
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0) := by
  let L:=Real.log (1/p.ε)
  have big : (4:ℝ)≤H := (by norm_num : (4:ℝ)≤2^514).trans fine
  have h0 : 0<H := by linarith only [big]
  have id : 1/p.ε=H^2 := (div_eq_iff ep.ne').mpr (by linarith only [scale])
  have l1 : 1≤L := by
    have ex := Real.exp_one_lt_three
    apply (Real.le_log_iff_exp_le (one_div_pos.mpr ep)).mpr
    rw [id];nlinarith only [ex,mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) big]
  let D:=10^27*L
  have Dp : 0<D := by dsimp only [D];positivity [l1]
  have large : 10^27*H≤c := by
    have q : 10^27≤D := by dsimp only [D];linarith only [l1]
    have qq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤10^27) q
    nlinarith only [mul_le_mul_of_nonneg_right (show 10^27≤D^2 by nlinarith only [qq]) h0.le,low]
  have cp : 0<c := (mul_pos (by norm_num : (0:ℝ)<10^27) h0).trans_le large
  have r0 := Real.sqrt_nonneg (c*H)
  have r := Real.sq_sqrt (mul_nonneg cp.le h0.le)
  have left : Real.sqrt (c*H)≤c/D := by
    apply (le_div_iff₀ Dp).mpr
    apply (sq_le_sq₀ (mul_nonneg r0 Dp.le) cp.le).mp
    rw [mul_pow,r];nlinarith only [mul_le_mul_of_nonneg_left low cp.le]
  have right : Real.sqrt (c*H)≤1/p.ε := by
    rw [id];apply (sq_le_sq₀ r0 (sq_nonneg H)).mp
    rw [r];nlinarith only [mul_le_mul_of_nonneg_right high h0.le]
  apply hard I rp gp ep eu hn norm scale fine large hp T
  dsimp only
  rw [min_eq_left (le_min left right),r]
  exact price

end LongTails.Proofs.SeparableLogisticRelayJoin
