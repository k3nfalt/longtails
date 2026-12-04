import LongTails.Proofs.SeparableLogisticClippedDelay
import LongTails.Proofs.SeparableLogisticRelayJoin

namespace LongTails.Proofs.SeparableLogisticPaddedProfile

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

noncomputable def size (c ε H L : ℝ) :=
  min (min c (1/ε)) (min (Real.sqrt (c*H)) (max ((c/(ε*L))^(1/3:ℝ)) (c/L)))

lemma window {c ε H L : ℝ} (hp : 0<H) (ep : 0<ε) (scale : ε*H^2=1)
    (lp : 1≤L) (low : H*L^2≤c) (high : c≤H^3) : size c ε H L=Real.sqrt (c*H) := by
  have l0 := zero_lt_one.trans_le lp
  have hc : H≤c := by
    nlinarith only [low,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) lp) hp.le]
  have cp:=hp.trans_le hc
  have rs:=Real.sq_sqrt (mul_nonneg cp.le hp.le)
  have rp:=Real.sqrt_nonneg (c*H)
  have rc : Real.sqrt (c*H)≤c := (sq_le_sq₀ rp cp.le).mp
    (by nlinarith only [rs,mul_le_mul_of_nonneg_left hc cp.le])
  have re : Real.sqrt (c*H)≤1/ε := by
    rw [show 1/ε=H^2 from (div_eq_iff ep.ne').mpr (by linarith only [scale])]
    apply (sq_le_sq₀ rp (sq_nonneg H)).mp
    nlinarith only [rs,mul_le_mul_of_nonneg_right high hp.le]
  have rl : Real.sqrt (c*H)≤c/L := by
    apply (le_div_iff₀ l0).mpr
    apply (sq_le_sq₀ (mul_nonneg rp l0.le) cp.le).mp
    rw [mul_pow,rs];nlinarith only [mul_le_mul_of_nonneg_left low cp.le]
  unfold size
  rw [min_eq_left (rl.trans (le_max_right ..)),min_eq_right (le_min rc re)]

set_option exponentiation.threshold 2048 in
lemma hard {p : Params} (I : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<Real.log 2) (hn : 4≤(p.n:ℕ)) {η : ℝ} (hp : 0<η) (T : ℕ)
    (price : let c:=(p.R/p.γ)^2
      let H:=1/Real.sqrt p.ε
      let L:=Real.log (1/p.ε)
      T≤⌊(size c p.ε H L)^2/Real.exp 38200⌋₊) :
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0) := by
  by_cases z : T=0
  · subst T;exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩
  let c:=(p.R/p.γ)^2
  let H:=1/Real.sqrt p.ε
  let L:=Real.log (1/p.ε)
  let Y:=(c/(p.ε*L))^(1/3:ℝ)
  let U:=size c p.ε H L
  let K:ℝ:=10^27
  let X:=U/K
  have cp : 0<c := sq_pos_of_pos (div_pos rp gp)
  have hpH : 0<H := one_div_pos.mpr (Real.sqrt_pos.mpr ep)
  have kp : 1≤K := by norm_num [K]
  have k0 := zero_lt_one.trans_le kp
  have small : p.ε<1 := eu.trans (by linarith only [Real.log_two_lt_d9])
  have lp : 0<L := Real.log_pos ((one_lt_div ep).mpr small)
  have yp : 0<Y := Real.rpow_pos_of_pos (div_pos cp (mul_pos ep lp)) _
  have up : 0<U := lt_min (lt_min cp (one_div_pos.mpr ep))
    (lt_min (Real.sqrt_pos.mpr (mul_pos cp hpH)) (yp.trans_le (le_max_left ..)))
  have uc : U≤c := (min_le_left ..).trans (min_le_left ..)
  have ue : U≤1/p.ε := (min_le_left ..).trans (min_le_right ..)
  have ur : U≤Real.sqrt (c*H) := (min_le_right ..).trans (min_le_left ..)
  have um : U≤max Y (c/L) := (min_le_right ..).trans (min_le_right ..)
  have xu : X≤U := div_le_self up.le kp
  have xp : 0<X := div_pos up k0
  have hscale : p.ε*H^2=1 := by dsimp only [H];rw [div_pow,one_pow,Real.sq_sqrt ep.le];field_simp
  have hsq : H^2=1/p.ε := (eq_div_iff ep.ne').mpr (by linarith only [hscale])
  have cap : (T:ℝ)≤U^2/Real.exp 38200 := (Nat.cast_le.mpr price).trans (Nat.floor_le (by positivity))
  have cut : (T:ℝ)≤X^2/Real.exp 38000 := by
    have eb : K^2≤Real.exp 200 := by
      have q:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 200
      rw [←Real.exp_nat_mul] at q;norm_num only [Nat.cast_ofNat,mul_one] at q
      dsimp only [K];norm_num;linarith only [q]
    have eq : Real.exp 38200=Real.exp 38000*Real.exp 200 := by rw [←Real.exp_add];norm_num
    apply cap.trans
    dsimp only [X];rw [div_pow,div_div,eq]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left eb (Real.exp_pos (38000:ℝ)).le]
  have floor_of_le {a : ℝ} (xa : X≤a) : T≤⌊a^2/Real.exp 38000⌋₊ := by
    have a0 := xp.le.trans xa
    exact (Nat.le_floor_iff (by positivity)).mpr (cut.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ xp.le xa 2) (Real.exp_pos _).le))
  by_cases old : X≤Y
  · exact SeparableLogisticClippedDelay.hard I rp gp ep eu hn η hp T (floor_of_le (le_min
      (xu.trans uc) (le_min (xu.trans ue) old)))
  have win : U≤c/L := (le_max_iff.mp um).resolve_left (fun h=>old (xu.trans h))
  have xcap : X≤c/(K*L) := by
    dsimp only [X];rw [div_le_div_iff₀ k0 (mul_pos k0 lp)]
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ lp).mp win) k0.le]
  have one : (1:ℝ)≤T := by exact_mod_cast Nat.pos_of_ne_zero z
  have eb : Real.exp 38200≤U^2 := by simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos _)).mp (one.trans cap)
  have fine : 2^514≤H := by
    by_contra! no
    have he : U≤(2:ℝ)^1028 := by
      rw [←show (514:ℕ)*2=1028 by decide,pow_mul]
      exact (ue.trans_eq hsq.symm).trans (pow_le_pow_left₀ hpH.le no.le 2)
    have ex := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 2057
    rw [←Real.exp_nat_mul] at ex;norm_num only [Nat.cast_ofNat,mul_one] at ex
    have strict := Real.exp_lt_exp.mpr (by norm_num : (2057:ℝ)<38200)
    have bounded := pow_le_pow_left₀ up.le he 2
    rw [←pow_mul] at bounded
    exact (not_lt_of_ge (eb.trans bounded)) (lt_of_le_of_lt
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1028*2≤2057 by decide)).trans ex) strict)
  have l1 : 1≤L := by
    apply (Real.le_log_iff_exp_le (one_div_pos.mpr ep)).mpr
    rw [←hsq]
    have b : 4≤H := (by norm_num : (4:ℝ)≤2^514).trans fine
    nlinarith only [Real.exp_one_lt_three,mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) b]
  have y3 : Y^3=c/(p.ε*L) := by
    dsimp only [Y];rw [one_div];exact Real.rpow_inv_natCast_pow (div_nonneg cp.le (mul_pos ep lp).le) (by decide : (3:ℕ)≠0)
  have high : K*H≤c := by
    by_contra! no
    have cap' : X≤H/L := by
      apply xcap.trans
      rw [div_le_div_iff₀ (mul_pos k0 lp) lp]
      nlinarith only [mul_le_mul_of_nonneg_right no.le lp.le]
    have xL := (le_div_iff₀ lp).mp cap'
    have xh : X≤H := cap'.trans (div_le_self hpH.le l1)
    have x2 := pow_le_pow_left₀ xp.le xh 2
    have bound := mul_le_mul_of_nonneg_right x2 ep.le
    have cube := pow_lt_pow_left₀ (lt_of_not_ge old) yp.le (by decide : (3:ℕ)≠0)
    rw [y3,div_lt_iff₀ (mul_pos ep lp)] at cube
    have d := (le_div_iff₀ (mul_pos k0 lp)).mp xcap
    have e : p.ε*X^2≤1 := by linarith only [hscale,bound]
    nlinarith only [cube,mul_le_mul_of_nonneg_right e (mul_nonneg xp.le lp.le),d,
      mul_le_mul_of_nonneg_right kp (mul_nonneg xp.le lp.le)]
  apply SeparableLogisticRelayJoin.hard I rp gp ep eu hn rfl hscale fine high hp T
  exact floor_of_le (le_min (xu.trans ur) (le_min xcap (xu.trans ue)))

end LongTails.Proofs.SeparableLogisticPaddedProfile
