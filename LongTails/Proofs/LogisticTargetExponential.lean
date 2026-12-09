import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticFineProfile

open Real
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

set_option exponentiation.threshold 20000

lemma exponential_hard {row : Regime} {p : Params} (hp : (rowSpec row).valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) {s : ℝ} (s0 : 0 ≤ s)
    (sH : s ≤ log (1/sqrt p.ε)) (sn : 256*s ≤ (p.n : ℝ))
    (sc : 2^90*s ≤ (p.R/p.γ)^2) {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊exp (s/2)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hp' := hp
  obtain ⟨⟨⟨ep, gp, ⟨I⟩⟩, eu⟩, n5, hc, _⟩ := hp'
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
    have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
    have gg : 0 < g := div_pos gp rp
    have inv : c*g^2 = 1 := by dsimp [c,g]; field_simp
    have eqc : 1/g^2 = c := (div_eq_iff (sq_pos_of_pos gg).ne').mpr inv.symm
    have g1 : g ≤ 1 := by nlinarith only [inv,hc,gg,sq_nonneg (g-1),
      mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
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
    have eps : p.ε ≤ 1/Y^2 := by
      have h := pow_le_pow_left₀ yp.le hY 2
      rw [div_pow, one_pow, sq_sqrt ep.le] at h
      rw [le_div_iff₀ (sq_pos_of_pos yp), mul_comm]
      exact (le_div_iff₀ ep).mp h
    have en : 1/Y^2 < log 2 := by
      have n : 5 ≤ (p.n : ℝ) := by exact_mod_cast n5
      have y5 := n.trans room
      have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (5:ℝ)) y5 2
      apply (div_lt_iff₀ (sq_pos_of_pos yp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ log 2 by positivity),log_two_gt_d9]
    let I' : Instance {p with ε := 1/Y^2} := ⟨SeparableLogisticFineProfile.retarget I.val _,I.property⟩
    apply Exists.elim (p := fun D : Instance {p with ε := 1/Y^2} =>
      1/Y^2 < loss D.val ((stoppedStep D.val η)^[t] 0)) _ (fun D h =>
        SeparableLogisticFineProfile.transfer eps D h)
    apply SeparableLogisticFineProfile.at_scale I' gg g1 rp
      (show p.R*g = p.γ by dsimp [g]; field_simp) hη (by change 0 < 1/Y^2; positivity) en
      (show 1/Y^2*Y^2 = 1 by field_simp) room
      (by rw [ly]; change 128*(1+s) ≤ (p.n:ℝ); linarith)
      (by rw [ly,eqc]; linarith only [hs,sc]) t
    apply ht.trans (Nat.floor_mono _)
    simp only [SeparableLogisticAttenuatedHorizon.distance, ly, eqc]
    change exp (s/2)/2^18000 ≤ Y/(2^18000*g^2*exp (3*max 0 (X-4))*max 1 (log c/Y))
    have hd := le_trans (mul_le_mul_of_nonneg_left lossScale (sq_nonneg g)) (le_of_eq (mul_comm _ _ |>.trans inv))
    have hE := exp_le_exp.mpr xle
    have pos : 0 < max 1 (log c/Y) := zero_lt_one.trans_le (le_max_left ..)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have prod := mul_le_mul (mul_le_mul_of_nonneg_left hE (exp_pos (s/2)).le) hd
      (mul_nonneg (sq_nonneg g) pos.le) (by positivity)
    have half : exp (s/2)*exp (s/2) = Y := by rw [← exp_add,add_halves]
    rw [half, mul_one] at prod
    nlinarith only [mul_le_mul_of_nonneg_left prod (show 0 ≤ (2:ℝ)^18000 by positivity)]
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

private lemma proportional_hard {row : Regime} {p : Params} (hp : (rowSpec row).valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) {x : ℝ} (xz : 0 ≤ x) (xn : x ≤ p.n)
    (xc : x ≤ (p.R/p.γ)^2) (xl : x ≤ threshold*log (1/sqrt p.ε))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (x/2^94)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have l1 := (precision hp.1.1.1 hp.2.1 fine).1
  unfold threshold at xl
  apply exponential_hard hp fine (s := x/2^93) (by positivity)
    (by linarith) (by linarith) (by linarith) hη t
  rwa [div_div, show (2:ℝ)^93*2=2^94 by norm_num]

lemma rank_hard {row : Regime} (hr : row = .rank ∨ row = .fewRank)
    {p : Params} (hp : (rowSpec row).valid p) {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊exp ((p.R/p.γ)^2/2^94)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  rcases hr with rfl | rfl <;> obtain ⟨fine,hn,hc⟩ := hp.2.2.2
  · exact proportional_hard hp fine (sq_nonneg _) (hc.le.trans hn) le_rfl hc.le hη t ht
  · exact proportional_hard hp fine (sq_nonneg _) hc le_rfl (hc.trans hn.le) hη t ht

lemma few_samples_hard {p : Params} (hp : (rowSpec .fewSamples).valid p) {η : ℝ}
    (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp ((p.n:ℝ)/2^94)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨fine,hn,hc,_⟩ := hp.2.2.2
  exact proportional_hard hp fine (by positivity) le_rfl hc.le hn.le hη t ht

lemma middle_hard {p : Params} (hp : (rowSpec .middle).valid p) {η : ℝ}
    (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (log (1/sqrt p.ε)/2)/2^18000⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨fine,hn,hc,_⟩ := hp.2.2.2
  have l1 := (precision hp.1.1.1 hp.2.1 fine).1
  unfold threshold at hn hc
  exact exponential_hard hp fine (zero_le_one.trans l1) le_rfl
    (by linarith only [hn,l1]) (by linarith only [hc,l1]) hη t ht

end LongTails.Proofs.LogisticTargetLoss
