import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticWeightedHorizon
import LongTails.Proofs.SeparableLogisticPairRuns.Middle
import LongTails.Proofs.SeparableLogisticLargeRuns.Hard
import LongTails.Proofs.SeparableLogisticVariablePadding

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

set_option exponentiation.threshold 1024 in
lemma large_scale {p : Params} (hp : spec.valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (large : 1/sqrt p.ε ≤ (p.R/p.γ)^2)
    {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊(p.R/p.γ)^2*(1/sqrt p.ε)/2^720⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have ⟨n5, hc, ep, eu, gp, _⟩ := hp
  have rp : 0 < p.R := by
    obtain ⟨I⟩ := instance_exists hp
    exact (SeparableLogisticNormalization.rows_scaled I gp).1
  set H := 1/sqrt p.ε with hH
  set c := (p.R/p.γ)^2 with hcdef
  have H0 : 0 < H := by positivity
  have c0 : 0 < c := H0.trans_le large
  have cH := mul_pos c0 H0
  have pay : (t:ℝ) ≤ c*H/2^720 := (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  by_cases small : H ≤ 10^201
  · obtain ⟨_, acc, hm⟩ := precision ep n5 fine
    apply practical hp hη t
    apply ht.trans (Nat.floor_mono _)
    rw [min_eq_left hm]
    have n : 5 ≤ (p.n:ℝ) := by exact_mod_cast n5
    have a : 1 ≤ (log 2-p.ε)*(p.n:ℝ) :=
      (by norm_num : (1:ℝ) ≤ (1/2)*5).trans (mul_le_mul
        (by linarith only [acc,log_two_gt_d9]) n (by norm_num) (by linarith only [eu]))
    have s : H/2^720 ≤ (log 2-p.ε)*(p.n:ℝ)/2^42 := by
      have : H/2^720 ≤ 1/2^42 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_right small (by positivity)).trans (by norm_num)
      exact this.trans (div_le_div_of_nonneg_right a (by positivity))
    change c*H/2^720 ≤ c*(log 2-p.ε)*(p.n:ℝ)/2^42
    rw [mul_div_assoc, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left s c0.le
  push Not at small
  have scale : p.ε*H^2 = 1 := by
    rw [hH, div_pow, one_pow, sq_sqrt ep.le]; field_simp
  have cbig : (10:ℝ)^201 ≤ c := small.le.trans large
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3 < (p.n : ℕ); omega)
    rp gp ep (c-1) (by linarith) (by linarith) η hη t
  dsimp only
  intro _ α hα _
  have α0 : 0 < α := by linarith
  let q : Params := ⟨3,2*p.ε,p.R/sqrt (c-1),p.R⟩
  let B := α*p.R^2/3
  have rate : 3*B = α*p.R^2 := by dsimp only [B]; ring
  have C0 : 0 < c-1 := by linarith
  have qg : 0 < q.γ := div_pos rp (sqrt_pos.mpr C0)
  have cond : c-1 = (q.R/q.γ)^2 := by
    change c-1 = (p.R/(p.R/sqrt (c-1)))^2
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ rp.ne', sq_sqrt C0.le]
  have r := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r0 := sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have r1 : 4/3 ≤ sqrt 2 := le_sqrt_of_sq_le (by norm_num)
  have r2 : sqrt 2 ≤ 2 := by nlinarith only [r, r0, r1]
  obtain ⟨A, hA⟩ : ∃ A, A = H/sqrt 2 := ⟨_, rfl⟩
  have AH : A*sqrt 2 = H := by rw [hA]; field_simp
  have A0 : 0 < A := by rw [hA]; positivity
  have risk : q.ε*A^2 = 1 := by
    change 2*p.ε*A^2 = 1
    rw [← scale, ← AH, mul_pow, r]; ring
  have A1 : H ≤ 2*A := by rw [← AH, mul_comm]; exact mul_le_mul_of_nonneg_right r2 A0.le
  have A2 : 4/3*A ≤ H := by rw [← AH, mul_comm]; exact mul_le_mul_of_nonneg_left r1 A0.le
  have Ac : A ≤ c-1 := by linarith
  have time : (t:ℝ) < (c-1)*A/10^74 := by
    have g : c*H ≤ 4*((c-1)*A) := by
      calc
        c*H ≤ (2*(c-1))*(2*A) := mul_le_mul (by linarith) A1 H0.le (by linarith)
        _ = _ := by ring
    have z := mul_pos C0 A0
    refine pay.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      c*H*10^74 ≤ 4*((c-1)*A)*10^74 := mul_le_mul_of_nonneg_right g (by positivity)
      _ = (c-1)*A*(4*10^74) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by norm_num) z
  have B0 : 0 < B := by positivity
  by_cases short : 10^28*B < A
  · have g2 : (1/sqrt (c-1))^2 = 1/(c-1) := by rw [div_pow, one_pow, sq_sqrt C0.le]
    have g0 : 0 < 1/sqrt (c-1) := one_div_pos.mpr (sqrt_pos.mpr C0)
    have g8 : 1/sqrt (c-1) ≤ 1/8 :=
      one_div_le_one_div_of_le (by norm_num) (le_sqrt_of_sq_le (by linarith))
    have qe : 0 < q.ε := mul_pos (by norm_num) ep
    have tiny : q.ε ≤ 1/100 := by
      have : (100:ℝ) ≤ A^2 := by nlinarith
      nlinarith
    have q3 : (q.n:ℝ) = 3 := rfl
    obtain ⟨D, fail⟩ := SeparableLogisticShortStep.hard (p := q) (k := 2) (by decide) rfl g0 g8 rp
      (by change p.R*(1/sqrt (c-1)) = p.R/sqrt (c-1); ring) B0 qe
      (by linarith [log_two_gt_d9]) (by rw [q3]; linarith) t (by
        rw [q3, g2]
        calc
          3*q.ε*(t:ℝ)*(B*(1/(c-1))) ≤ 3*q.ε*((c-1)*A/10^74)*(A/10^28*(1/(c-1))) := by
            have : B ≤ A/10^28 := by rw [le_div_iff₀ (by positivity)]; linarith
            gcongr
          _ = 3*(q.ε*A^2)/10^102 := by field_simp
          _ ≤ 1/4096 := by rw [risk]; norm_num)
    have e : B*(q.n:ℝ)/q.R^2 = α := by
      rw [q3]; change α*p.R^2/3*3/p.R^2 = α; field_simp
    rw [e] at fail
    exact ⟨D, fail t le_rfl⟩
  by_cases middle : 10^36*B ≤ (c-1)*log A
  · obtain ⟨D, fail⟩ := SeparableLogisticPairRuns.middle (p := q) rfl rp qg
      (mul_pos (by norm_num) ep) cond risk.le (by linarith) Ac (not_lt.mp short) middle rate
    exact ⟨D, fail t time⟩
  · obtain ⟨D, fail⟩ := SeparableLogisticLargeRuns.large (p := q) rfl
      (by linarith : (10:ℝ)^100 ≤ A) Ac (le_of_not_ge middle) rp qg cond rate risk.le
    refine ⟨D, fail t (time.le.trans ?_)⟩
    exact div_le_div_of_nonneg_left (mul_pos C0 A0).le (by positivity) (by norm_num)

lemma large_hard {p : Params} (hp : spec.valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (large : 1/sqrt p.ε ≤ (p.R/p.γ)^2)
    {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊(p.R/p.γ)^2*(1/sqrt p.ε)/exp (10^34)⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  apply large_scale hp fine large hη t
  apply ht.trans (Nat.floor_mono _)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  norm_num
  linarith only [log_two_lt_d9]

end LongTails.Proofs.LogisticTargetLoss
