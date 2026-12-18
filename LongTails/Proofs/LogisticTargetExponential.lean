import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticFineProfile

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

set_option exponentiation.threshold 20000

lemma exponential_hard {p : Params} (hp : spec.valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) {s : ℝ} (s1 : 1 ≤ s)
    (sH : s ≤ log (1/sqrt p.ε)) (sn : 256*s ≤ (p.n : ℝ))
    (sc : 2^90*s ≤ (p.R/p.γ)^2) {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊exp (3*s/4)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨I⟩ := instance_exists hp
  have ⟨n5, hc, ep, _, gp, margin_le_radius⟩ := hp
  let Y := exp s
  have yp : 0 < Y := exp_pos _
  have y1 : 1 ≤ Y := one_le_exp (zero_le_one.trans s1)
  have ly : log Y = s := log_exp _
  let c := (p.R/p.γ)^2
  change 64 ≤ c at hc
  change 2^90*s ≤ c at sc
  have cp : 0 < c := by linarith
  by_cases room : (p.n : ℝ) ≤ Y ∧ c ≤ Y
  · let g := p.γ/p.R
    have rp := gp.trans_le margin_le_radius
    have gg : 0 < g := div_pos gp rp
    have inv : c*g^2 = 1 := by dsimp [c,g]; field_simp
    have eqc : 1/g^2 = c := (div_eq_iff (sq_pos_of_pos gg).ne').mpr inv.symm
    have hs : 1+s ≤ 2*s := by linarith
    have hsq := mul_le_mul_of_nonneg_right sc (sq_nonneg g)
    have root : 2^40*g*sqrt (1+s) ≤ 1/16 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      rw [mul_pow, mul_pow, sq_sqrt (by linarith)]
      nlinarith only [hsq, inv, mul_le_mul_of_nonneg_right hs (sq_nonneg g)]
    let X := 2^40*g*(1+s)*sqrt (1+s)
    have xle : 3*max 0 (X-4) ≤ s/4 := by
      have h := mul_le_mul_of_nonneg_right root (show 0 ≤ 1+s by linarith)
      dsimp only [X]; rw [mul_max_of_nonneg _ _ (by norm_num)]
      apply max_le <;> nlinarith only [h,s1]
    have hY : Y ≤ 1/sqrt p.ε := (exp_le_exp.mpr sH).trans_eq (exp_log (by positivity))
    apply SeparableLogisticFineProfile.at_smaller_scale I gg rp
      (show p.R*g = p.γ by dsimp [g]; field_simp) hη (by positivity)
      (show p.ε*(1/sqrt p.ε)^2 = 1 by rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp)
      hY room.1 (by rw [ly]; linarith only [hs,sn]) (by rw [ly,eqc]; linarith only [hs,sc])
      (by rw [eqc]; exact room.2) t
    apply ht.trans (Nat.floor_mono _)
    simp only [SeparableLogisticAttenuatedHorizon.distance, ly, eqc]
    change exp (3*s/4)/2^18000 ≤ c*Y/(2^18000*exp (3*max 0 (X-4)))
    have attenuation : exp (3*s/4)*exp (3*max 0 (X-4)) ≤ Y := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [xle])
    have product := mul_le_mul attenuation (show 1 ≤ c by linarith) zero_le_one yp.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left product (show 0 ≤ (2:ℝ)^18000 by positivity)]
  · apply practical hp hη t
    apply ht.trans (Nat.floor_mono _)
    obtain ⟨_, acc, hm⟩ := precision ep n5 fine
    rw [min_eq_left hm]
    change exp (3*s/4)/2^18000 ≤ c*(log 2-p.ε)*(p.n:ℝ)/2^42
    have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
    have big : Y ≤ c*(p.n:ℝ) := by
      by_cases h : (p.n:ℝ) ≤ Y
      · exact (le_of_not_ge fun z => room ⟨h,z⟩).trans (le_mul_of_one_le_right cp.le n1)
      · exact (le_of_not_ge h).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have h : exp (3*s/4) ≤ c*(p.n:ℝ) := (exp_le_exp.mpr (by linarith : 3*s/4 ≤ s)).trans big
    have e : 1/2*(c*(p.n:ℝ)) ≤ c*(log 2-p.ε)*(p.n:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ log 2-p.ε by
        linarith only [acc,log_two_gt_d9]) (mul_pos cp (zero_lt_one.trans_le n1)).le]
    calc
      _ ≤ c*(p.n:ℝ)/2^43 := div_le_div₀ (by positivity) h (by positivity) (by norm_num)
      _ = 1/2*(c*(p.n:ℝ))/2^42 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right e (by positivity)

lemma drop_prefactor {a b : ℝ} (h : a+12480 ≤ b) : exp a ≤ exp b/2^18000 := by
  have two : (2:ℝ)^18000 ≤ exp 12480 := by
    rw [← exp_log (show (0:ℝ) < 2^18000 by positivity), log_pow]
    exact exp_le_exp.mpr (by norm_num; linarith only [log_two_lt_d9])
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp a*exp 12480 := mul_le_mul_of_nonneg_left two (exp_pos _).le
    _ = exp (a+12480) := (exp_add ..).symm
    _ ≤ _ := exp_le_exp.mpr h

lemma proportional_scale {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) {x : ℝ} (xn : x ≤ p.n)
    (xc : x ≤ (p.R/p.γ)^2) (xl : x ≤ 2^91*log (1/sqrt p.ε))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (x/2^99)/2⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases large : 26000 ≤ x/2^91
  · apply exponential_hard hp fine (s := x/2^91) (by linarith)
      (by linarith) (by linarith) (by linarith) hη t
    apply ht.trans (Nat.floor_mono _)
    exact (half_le_self (exp_pos _).le).trans (drop_prefactor (by linarith))
  obtain ⟨_, acc, hm⟩ := precision hp.2.2.1 hp.1 fine
  apply practical hp hη t
  by_cases tiny : x/2^99 ≤ 1/2
  · have e : exp (x/2^99) < 2 := by
      have sq : exp (1/2)^2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      have h := exp_le_exp.mpr tiny
      nlinarith only [h, sq, exp_one_lt_three, exp_pos (1/2:ℝ)]
    have z : t = 0 := by
      have z := Nat.floor_eq_zero.mpr ((div_lt_one (by norm_num)).mpr e)
      omega
    rw [z]; exact Nat.zero_le _
  apply ht.trans (Nat.floor_mono _)
  rw [min_eq_left hm]
  have x0 : 2^98 ≤ x := by linarith
  have e : exp (x/2^99) ≤ 2^153 := by
    rw [← exp_log (show (0:ℝ) < 2^153 by positivity), log_pow]
    exact exp_le_exp.mpr (by norm_num; linarith only [large, log_two_gt_d9])
  have room : x*x ≤ (p.R/p.γ)^2*(p.n:ℝ) := mul_le_mul xc xn (by linarith) (sq_nonneg _)
  have wide : (1/2)*((p.R/p.γ)^2*(p.n:ℝ)) ≤ (log 2-p.ε)*((p.R/p.γ)^2*(p.n:ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [acc,log_two_gt_d9]) (by positivity)
  have sq := mul_self_le_mul_self (by positivity) x0
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [e, room, wide, sq]

lemma middle_depth {L c : ℝ} (l1 : 1 ≤ L) (hc : 2^91*L ≤ c) (band : c < L^3) :
    2^45 ≤ L := by
  by_contra! z
  have h := pow_le_pow_left₀ (zero_le_one.trans l1) z.le 2
  nlinarith only [hc, band, mul_le_mul_of_nonneg_right h (zero_le_one.trans l1), l1]

lemma middle_scale {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : 2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ)) (hc : 2^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < (log (1/sqrt p.ε))^3)
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (log (1/sqrt p.ε)/2)⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have l1 := (precision hp.2.2.1 hp.1 fine).1
  have deep := middle_depth l1 hc band
  apply exponential_hard hp fine l1 le_rfl
    (by linarith only [hn,l1]) (by linarith only [hc,l1]) hη t
  exact ht.trans (Nat.floor_mono (drop_prefactor (by linarith only [deep])))

lemma proportional_hard {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) {x : ℝ} (xz : 0 ≤ x) (xn : x ≤ p.n)
    (xc : x ≤ (p.R/p.γ)^2) (xl : x ≤ 2^91*log (1/sqrt p.ε))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (x/2^94)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases wide : 1 ≤ x/2^91
  · apply exponential_hard hp fine wide (by linarith) (by linarith) (by linarith) hη t
    apply ht.trans (Nat.floor_mono _)
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [xz])) (by positivity)
  have sm : exp (x/2^94) < 3 := (exp_le_exp.mpr (by linarith : x/2^94 ≤ 1)).trans_lt exp_one_lt_three
  have z := Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith only [sm] :
    exp (x/2^94) < (2:ℝ)^18000))
  exact practical hp hη t ((ht.trans_eq z).trans (Nat.zero_le _))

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
  apply middle_scale hp fine hn hc band hη t
  apply ht.trans (Nat.floor_mono _)
  exact (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2^18000)).trans
    (exp_le_exp.mpr (by linarith only [root]))

end LongTails.Proofs.LogisticTargetLoss
