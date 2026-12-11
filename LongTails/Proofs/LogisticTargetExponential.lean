import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticFineProfile

open Real
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

set_option exponentiation.threshold 20000

lemma exponential_hard {p : Params} (hp : spec.valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) {s : ℝ} (s0 : 0 ≤ s)
    (sH : s ≤ log (1/sqrt p.ε)) (sn : 256*s ≤ (p.n : ℝ))
    (sc : 2^90*s ≤ (p.R/p.γ)^2) {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊exp (s/2)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨I⟩ := instance_exists hp
  have ⟨n5, hc, ep, eu, gp, margin_le_radius⟩ := hp
  by_cases small : s ≤ 1
  · have h : exp (s/2) < 3 := (exp_le_exp.mpr (by linarith : s/2 ≤ 1)).trans_lt exp_one_lt_three
    have z := Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith only [h] :
      exp (s/2) < (2:ℝ)^18000))
    have te : t = 0 := by omega
    exact ⟨I, by simpa only [te, Function.iterate_zero_apply, loss_zero] using eu⟩
  have s1 : 1 ≤ s := le_of_not_ge small
  let Y := exp s
  have yp : 0 < Y := exp_pos _
  have y1 : 1 ≤ Y := one_le_exp s0
  have ly : log Y = s := log_exp _
  let c := (p.R/p.γ)^2
  change 64 ≤ c at hc
  change 2^90*s ≤ c at sc
  have cp : 0 < c := by linarith
  by_cases room : (p.n : ℝ) ≤ Y
  · let g := p.γ/p.R
    have rp := gp.trans_le margin_le_radius
    have gg : 0 < g := div_pos gp rp
    have inv : c*g^2 = 1 := by dsimp [c,g]; field_simp
    have eqc : 1/g^2 = c := (div_eq_iff (sq_pos_of_pos gg).ne').mpr inv.symm
    have g1 : g ≤ 1 := (div_le_one rp).mpr margin_le_radius
    have hs : 1+s ≤ 2*s := by linarith
    have hsq := mul_le_mul_of_nonneg_right sc (sq_nonneg g)
    have root : 2^40*g*sqrt (1+s) ≤ 1/16 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      rw [mul_pow, mul_pow, sq_sqrt (by linarith)]
      nlinarith only [hsq, inv, mul_le_mul_of_nonneg_right hs (sq_nonneg g)]
    let X := 2^40*g*(1+s)*sqrt (1+s)
    have xle : 3*max 0 (X-4) ≤ s/2 := by
      have h := mul_le_mul_of_nonneg_right root (show 0 ≤ 1+s by linarith)
      dsimp only [X]; rw [mul_max_of_nonneg _ _ (by norm_num)]
      apply max_le <;> nlinarith only [h,s1]
    have lossScale : max 1 (log c/Y) ≤ c := max_le (by linarith) ((div_le_iff₀ yp).mpr
      ((log_le_sub_one_of_pos cp).trans (by linarith only [le_mul_of_one_le_right cp.le y1])))
    have hY : Y ≤ 1/sqrt p.ε := (exp_le_exp.mpr sH).trans_eq (exp_log (by positivity))
    apply SeparableLogisticFineProfile.at_smaller_scale I gg g1 rp
      (show p.R*g = p.γ by dsimp [g]; field_simp) hη (by positivity)
      (show p.ε*(1/sqrt p.ε)^2 = 1 by rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp)
      hY room (by rw [ly]; linarith only [hs,sn]) (by rw [ly,eqc]; linarith only [hs,sc]) t
    apply ht.trans (Nat.floor_mono _)
    simp only [SeparableLogisticAttenuatedHorizon.distance, ly, eqc]
    change exp (s/2)/2^18000 ≤ c*Y/(2^18000*exp (3*max 0 (X-4))*max 1 (log c/Y))
    have attenuation : exp (s/2)*exp (3*max 0 (X-4)) ≤ Y := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [xle])
    have pos : 0 < max 1 (log c/Y) := zero_lt_one.trans_le (le_max_left ..)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have product := mul_le_mul attenuation lossScale pos.le yp.le
    nlinarith only [mul_le_mul_of_nonneg_left product (show 0 ≤ (2:ℝ)^18000 by positivity)]
  · apply practical hp hη t
    apply ht.trans (Nat.floor_mono _)
    obtain ⟨_, acc, hm⟩ := precision ep n5 fine
    rw [min_eq_left hm]
    change exp (s/2)/2^18000 ≤ c*(log 2-p.ε)*(p.n:ℝ)/2^42
    have a : 1 ≤ c*(log 2-p.ε) := by
      nlinarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2-p.ε by
        linarith only [acc,log_two_gt_d9]) cp.le,hc]
    have h : exp (s/2) ≤ (p.n:ℝ) := (exp_le_exp.mpr (by linarith : s/2 ≤ s)).trans (le_of_not_ge room)
    calc
      _ ≤ (p.n:ℝ)/2^42 := div_le_div₀ (by positivity) h (by positivity) (by norm_num)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa using mul_le_mul_of_nonneg_right a (show 0 ≤ (p.n:ℝ) by positivity)

lemma proportional_hard {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) {x : ℝ} (xz : 0 ≤ x) (xn : x ≤ p.n)
    (xc : x ≤ (p.R/p.γ)^2) (xl : x ≤ 2^91*log (1/sqrt p.ε))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (x/2^94)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have l1 := (precision hp.2.2.1 hp.1 fine).1
  apply exponential_hard hp fine (s := x/2^93) (by positivity)
    (by linarith) (by linarith) (by linarith) hη t
  rwa [div_div, show (2:ℝ)^93*2=2^94 by norm_num]

lemma middle_hard {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : 2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ)) (hc : 2^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < (log (1/sqrt p.ε))^3)
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (((p.R/p.γ)^2)^(1/3:ℝ)/2)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have l1 := (precision hp.2.2.1 hp.1 fine).1
  have root : ((p.R/p.γ)^2)^(1/3:ℝ) ≤ log (1/sqrt p.ε) := by
    have h := rpow_le_rpow (sq_nonneg _) band.le (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [← rpow_natCast (log (1/sqrt p.ε)) 3, ← rpow_mul (zero_le_one.trans l1),
      show (↑(3:ℕ):ℝ)*(1/3)=1 by norm_num, rpow_one] at h
  apply exponential_hard hp fine (zero_le_one.trans l1) le_rfl
    (by linarith only [hn,l1]) (by linarith only [hc,l1]) hη t
  exact ht.trans (Nat.floor_mono (div_le_div_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [root])) (by positivity)))

end LongTails.Proofs.LogisticTargetLoss
