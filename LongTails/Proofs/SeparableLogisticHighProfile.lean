import LongTails.Proofs.SeparableLogisticPaddedHighWindow
import LongTails.Proofs.SeparableLogisticPracticalLower
import LongTails.Proofs.SeparableLogisticThermalProfile

namespace LongTails.Proofs.SeparableLogisticHighProfile

open Real LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma power (n : ℕ) (h : n ≤ 1000) : (10:ℝ)^n<exp (10^34) := by
  rw [←exp_log (by norm_num : (0:ℝ)<10),←exp_nat_mul,exp_lt_exp,exp_log (by norm_num : (0:ℝ)<10)]
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
  have nr : (n:ℝ) ≤ 1000 := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n),nr]

lemma tail {p : Params} (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε) (hn : 4 ≤ (p.n:ℕ)) {η : ℝ} (rate : 0<η) (t : ℕ) :
    let c:=(p.R/p.γ)^2;let H:=1/sqrt p.ε
    6 ≤ H → H^3 ≤ c → (t:ℝ) ≤ c*H/exp (10^34) →
    ∃D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c H tall heavy paid
  let u:=c/2;let h:=H/2
  have hp : 0<H := by linarith only [tall]
  have cpos : 0<c := sq_pos_of_pos (div_pos rp gp)
  have hc : H ≤ c := (le_self_pow₀ (by linarith only [tall] : 1 ≤ H) (by decide : 3≠0)).trans heavy
  have sq : 36 ≤ H^2 := by convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) tall 2 using 1; norm_num
  have big : 33/4+1/10^6 ≤ u := by
    dsimp only [u];nlinarith only [mul_le_mul_of_nonneg_right sq hp.le,tall,heavy]
  have good : 3 ≤ h := by dsimp only [h];linarith only [tall]
  have zone : h^2 ≤ 10^45*u := by
    dsimp only [u,h];nlinarith only [mul_le_mul_of_nonneg_right tall (sq_nonneg H),heavy,cpos.le]
  have den : 0<SeparableLogisticHighWindow.divisor u h := by
    unfold SeparableLogisticHighWindow.divisor
    rw [ite_eq_left zone];split_ifs <;> norm_num
  have upper : 4*SeparableLogisticHighWindow.divisor u h ≤ exp (10^34) := by
    apply le_trans _ (power 216 (by decide)).le
    unfold SeparableLogisticHighWindow.divisor
    rw [ite_eq_left zone];split_ifs <;> norm_num
  apply SeparableLogisticPaddedHighWindow.padded rp gp ep hn rate t big good
  apply Nat.le_floor
  have q : H ≤ c*(1+log (max 1 (H/c))) := by
    nlinarith only [hc,mul_nonneg cpos.le (log_nonneg (le_max_left 1 (H/c)))]
  change (t:ℝ) ≤ c*min H (c*(1+log (max 1 (H/c))))/(4*SeparableLogisticHighWindow.divisor u h)
  rw [min_eq_left q]
  exact paid.trans (div_le_div_of_nonneg_left (mul_nonneg cpos.le hp.le) (by linarith only [den]) upper)

lemma hard {p : Params} (I : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<log 2) (hn : 4 ≤ (p.n:ℕ)) {η : ℝ} (rate : 0<η) (t : ℕ) :
    let c:=(p.R/p.γ)^2;let H:=1/sqrt p.ε
    t ≤ ⌊min 1 (2*(log 2-p.ε))*c*min c H/exp (10^34)⌋₊ →
    ∃D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c H price
  let a:=min 1 (2*(log 2-p.ε))
  let P:=a*c*min c H
  have hp : 0<H := one_div_pos.mpr (sqrt_pos.mpr ep)
  have cp : 0<c := sq_pos_of_pos (div_pos rp gp)
  have a0 : 0 ≤ a := le_min zero_le_one (by linarith only [eu])
  have a1 : a ≤ 1 := min_le_left ..
  have q0 : 0 ≤ P := mul_nonneg (mul_nonneg a0 cp.le) (le_min cp.le hp.le)
  have cover : P ≤ c*min c H := by
    apply mul_le_mul_of_nonneg_right _ (le_min cp.le hp.le)
    simpa using mul_le_mul_of_nonneg_right a1 cp.le
  have bill : (t:ℝ) ≤ P/exp (10^34) := (Nat.cast_le.mpr price).trans (Nat.floor_le (div_nonneg q0 (exp_pos _).le))
  have cH : P ≤ c*H := cover.trans (mul_le_mul_of_nonneg_left (min_le_right ..) cp.le)
  have scaled : p.ε*H^2=1 := by dsimp only [H];rw [div_pow,one_pow,sq_sqrt ep.le];field_simp
  by_cases easy : c ≤ H^3
  · apply SeparableLogisticThermalProfile.hard I rp gp ep eu hn rate
    exact price.trans (Nat.floor_mono (div_le_div_of_nonneg_right
      (le_min cover (by nlinarith only [cH,mul_le_mul_of_nonneg_right easy hp.le] : P ≤ H^4)) (exp_pos _).le))
  by_cases tall : 6 ≤ H
  · exact tail rp gp ep hn rate t tall (le_of_not_ge easy)
      (bill.trans (div_le_div_of_nonneg_right cH (exp_pos _).le))
  let Δ:=log 2-p.ε
  have dpos : 0 ≤ Δ := (sub_pos.mpr eu).le
  have small : H ≤ 6 := le_of_not_ge tall
  by_cases cb : 4 ≤ c
  · let M:=SeparableLogisticPracticalScale.samples p.n c p.ε
    let S:=SeparableLogisticPracticalScale.scale p.n c p.ε
    have m : 1 ≤ M := (SeparableLogisticPracticalScale.sample_bounds (by exact_mod_cast p.n.pos) cp ep eu).1
    have af : a ≤ 2*Δ := min_le_right ..
    have base : P ≤ 12*c*Δ := by
      have m0 : 0 ≤ min c H := le_min cp.le hp.le
      have pc : P ≤ (2*Δ*c)*6 := mul_le_mul (mul_le_mul_of_nonneg_right af cp.le)
        ((min_le_right ..).trans small) m0 (by positivity)
      nlinarith only [pc]
    have sf : S=(c-2)*Δ*M := by
      dsimp only [S,SeparableLogisticPracticalScale.scale,M,Δ]
      rw [max_eq_right (by linarith only [cb])]
    have cap : P ≤ 24*S := by
      rw [sf]
      nlinarith only [base,mul_le_mul_of_nonneg_right cb dpos,
        mul_le_mul_of_nonneg_left m (mul_nonneg (by linarith only [cb] : 0 ≤ c-2) dpos)]
    apply SeparableLogisticPracticalLower.hard I rp gp ep eu (by omega) rate t
    apply Nat.le_floor
    change (t:ℝ) ≤ S/2^40
    have expBound := (power 20 (by decide)).le
    have e : 24*(2:ℝ)^40 ≤ exp (10^34) := (by norm_num : 24*(2:ℝ)^40 ≤ 10^20).trans expBound
    have cheap := (le_div_iff₀ (exp_pos _)).mp bill
    nlinarith only [cheap,cap,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) t)]
  · have few : P ≤ 24 := by
      nlinarith only [cH,mul_le_mul (le_of_not_ge cb) small hp.le (by norm_num : (0:ℝ) ≤ 4)]
    have close : (t:ℝ)<1 := bill.trans_lt ((div_lt_one (exp_pos _)).mpr (few.trans_lt
      ((by norm_num : (24:ℝ) ≤ 10^2).trans_lt (power 2 (by decide)))))
    have z : t<1 := by exact_mod_cast close
    obtain rfl : t=0 := by omega
    exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩

end LongTails.Proofs.SeparableLogisticHighProfile
