import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticThermalProfile
import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveHard
import LongTails.Proofs.SeparableLogisticVariablePadding

open Real
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma large_hard {row : Regime} {p : Params} (hp : (rowSpec row).valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (large : 1/sqrt p.ε ≤ (p.R/p.γ)^2)
    {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊(p.R/p.γ)^2*(1/sqrt p.ε)/exp (10^34)⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hp' := hp
  obtain ⟨⟨⟨ep, gp, ⟨I⟩⟩, eu⟩, n5, hc, _⟩ := hp'
  have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
  let H := 1/sqrt p.ε
  let c := (p.R/p.γ)^2
  have hpH : 0 < H := by dsimp [H]; positivity
  have cp : 0 < c := sq_pos_of_pos (div_pos rp gp)
  change H ≤ c at large
  change 64 ≤ c at hc
  change t ≤ ⌊c*H/exp (10^34)⌋₊ at ht
  by_cases band : c ≤ H^3
  · apply SeparableLogisticThermalProfile.hard I rp gp ep eu (by omega) hη t
    have h : c*H ≤ H^4 := by nlinarith only [mul_le_mul_of_nonneg_right band hpH.le]
    change t ≤ ⌊min (c*min c H) (H^4)/exp (10^34)⌋₊
    simpa only [min_eq_right large,min_eq_left h] using ht
  have den : (10:ℝ)^220 ≤ exp (10^34) := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow, log_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]
  by_cases small : H ≤ 10^201
  · obtain ⟨_, acc, hm⟩ := precision ep n5 fine
    apply practical hp hη t
    apply ht.trans (Nat.floor_mono _)
    rw [min_eq_left hm]
    have n : 5 ≤ (p.n:ℝ) := by exact_mod_cast n5
    have a : 1 ≤ (log 2-p.ε)*(p.n:ℝ) :=
      (by norm_num : (1:ℝ) ≤ (1/2)*5).trans (mul_le_mul
        (by linarith only [acc,log_two_gt_d9]) n (by norm_num) (by linarith only [eu]))
    have b : H*2^42 ≤ exp (10^34) := (le_trans
      (mul_le_mul_of_nonneg_right small (by positivity)) (by norm_num : (10:ℝ)^201*2^42 ≤ 10^220)).trans den
    change c*H/exp _ ≤ c*(log 2-p.ε)*(p.n:ℝ)/2^42
    rw [mul_assoc c]
    apply (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left b cp.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (exp_pos ((10:ℝ)^34)).le) cp.le]
  have C1 : 1 ≤ c/2 := by linarith
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3 < (p.n : ℕ); omega)
    rp gp ep (c/2) C1 (by change c/2+1 ≤ c; linarith) η hη t
  dsimp only
  intro _ α ha _
  let q : Params := ⟨3,2*p.ε,p.R/sqrt (c/2),p.R⟩
  let h := 1/sqrt q.ε
  have qp : 0 < q.ε := by change 0 < 2*p.ε; positivity
  have qg : 0 < q.γ := div_pos rp (sqrt_pos.mpr (half_pos cp))
  have qc : (q.R/q.γ)^2 = c/2 := by
    change (p.R/(p.R/sqrt (c/2)))^2=c/2
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ rp.ne', sq_sqrt (by positivity)]
  have hs : q.ε*h^2 = 1 := by dsimp [h]; rw [div_pow,one_pow,sq_sqrt qp.le]; field_simp
  have hsH : p.ε*H^2 = 1 := by dsimp [H]; rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
  have hh : 0 < h := by dsimp only [h]; positivity
  have eq : 2*h^2 = H^2 := by
    apply (mul_left_cancel₀ ep.ne'); change 2*p.ε*h^2=1 at hs; linarith only [hs,hsH]
  have htwo : H ≤ 2*h := (sq_le_sq₀ hpH.le (by positivity)).mp (by nlinarith only [eq,sq_nonneg h])
  have hdeep : 10^200 ≤ h := by linarith only [htwo,lt_of_not_ge small]
  have H1 : 1 ≤ H := by linarith only [lt_of_not_ge small]
  have hsq : H^2 ≤ H^3 := by nlinarith only [mul_le_mul_of_nonneg_right H1 (sq_nonneg H)]
  have pay := (Nat.cast_le.mpr ht).trans (Nat.floor_le (div_nonneg (mul_nonneg cp.le hpH.le) (exp_pos _).le))
  apply LogisticUniformCollision.HighBox.all_steps (p:=q) rfl (by linarith only [ha,hη] : 0 < α)
    rp qg qp hs hdeep
  · rw [qc]; nlinarith only [eq,hsq,lt_of_not_ge band,cp]
  · rw [qc]
    apply (le_div_iff₀ (by positivity)).mpr
    have b := (le_div_iff₀ (exp_pos _)).mp pay
    have d : 4*10^97 ≤ exp ((10:ℝ)^34) := (by norm_num : (4:ℝ)*10^97 ≤ 10^220).trans den
    nlinarith only [b, mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left htwo cp.le]

end LongTails.Proofs.LogisticTargetLoss
