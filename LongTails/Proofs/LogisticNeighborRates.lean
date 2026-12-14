import LongTails.Proofs.LogisticNeighborRare
import LongTails.Proofs.LogisticNeighborDelay
import LongTails.Proofs.LogisticTargetLower
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.LogisticNeighbor

open Real SeparableLogisticExecution LongTails.Setups.SeparableLogisticLossGD
open LogisticTargetLoss (instance_exists precision)

variable {p : Params} {η : ℝ}

private lemma zero_miss (hp : spec.valid p) (t : ℕ) {r : ℝ} (ht : t ≤ ⌊r⌋₊) (small : r < 1) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨I⟩ := instance_exists hp
  rw [Nat.floor_eq_zero.mpr small] at ht
  refine ⟨I,?_⟩
  rw [Nat.eq_zero_of_le_zero ht,Function.iterate_zero_apply,loss_zero]
  exact hp.2.2.2.1

lemma cubic (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : 2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ))
    (gate : max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2)
    (room : (p.R/p.γ)^2 < 1/sqrt p.ε) (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊(p.R/p.γ)^2*(1/sqrt p.ε)/(2^64*exp 500*sqrt (log (1/sqrt p.ε)))⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let H := 1/sqrt p.ε
  let L := log H
  let κ := (p.R/p.γ)^2
  obtain ⟨hk,hc⟩ := max_le_iff.mp gate
  change 2^91*L ≤ κ at hk
  change L^3 ≤ κ at hc
  change κ < H at room
  have ep := hp.2.2.1
  have H0 : 0 < H := by dsimp only [H]; positivity
  have hl : 1 ≤ L := (precision ep hp.1 fine).1
  have lp := zero_lt_one.trans_le hl
  have kp : 0 < κ := by linarith
  by_cases hL : 128 ≤ L
  · have risk : p.ε*H^2=1 := by dsimp [H]; rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
    obtain ⟨I,fail⟩ := delay hp H0 rfl (show κ = (p.R/p.γ)^2 from rfl) hL
      (by change 512*L ≤ _; change 2^91*L ≤ _ at hn; linarith) fine
      (by change 2^32*L ≤ _; linarith) room.le risk.le hη
    refine ⟨I,fail t (ht.trans (Nat.floor_mono ?_))⟩
    have hx : attenuation L κ ≤ 500 := by
      unfold attenuation
      rw [div_le_iff₀ (sqrt_pos.mpr kp)]
      have h : L*sqrt L ≤ sqrt κ := by
        apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
        rw [mul_pow,sq_sqrt lp.le,sq_sqrt kp.le]
        linarith only [hc]
      linarith only [h]
    change κ*H/(2^64*exp 500*sqrt L) ≤ κ*H/(2^64*sqrt L*exp (attenuation L κ))
    rw [mul_right_comm _ (exp 500)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity))
  · apply zero_miss hp t ht
    change κ*H/(2^64*exp 500*sqrt L) < 1
    have hs : 1 ≤ sqrt L := by simpa only [sqrt_one] using sqrt_le_sqrt hl
    rw [div_lt_one (by positivity)]
    calc
      κ*H < H*H := mul_lt_mul_of_pos_right room H0
      _ = exp (L+L) := by rw [exp_add]; dsimp only [L]; rw [exp_log H0]
      _ ≤ exp 500 := exp_le_exp.mpr (by linarith)
      _ ≤ 2^64*exp 500*sqrt L :=
        (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2^64)).trans
          (le_mul_of_one_le_right (by positivity) hs)

lemma exponential (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {v : ℝ} (hv : 128 ≤ v) (vL : v ≤ log (1/sqrt p.ε)) (vn : 2^91*v ≤ (p.n:ℝ))
    (vk : 2^91*v ≤ (p.R/p.γ)^2) (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (v/2)⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let Y := exp v
  let κ := (p.R/p.γ)^2
  have ep := hp.2.2.1
  have yp : 0 < Y := exp_pos _
  have vp : 0 < v := by linarith
  change 2^91*v ≤ κ at vk
  have kp : 0 < κ := by linarith
  by_cases room : (p.n:ℝ) < Y ∧ κ < Y
  · have hY : Y ≤ 1/sqrt p.ε := (exp_le_exp.mpr vL).trans_eq (exp_log (by positivity))
    have risk : p.ε*Y^2 ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp.le hY 2) ep.le).trans_eq
      rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
    have hκ : 2^32*v ≤ κ := by linarith
    obtain ⟨I,fail⟩ := delay hp yp (log_exp v).symm rfl hv (by linarith) room.1 hκ room.2.le risk hη
    refine ⟨I,fail t (ht.trans (Nat.floor_mono ?_))⟩
    have hX := (attenuation_bounds hv hκ).2.1
    have h₁ : exp (v/2)*exp (attenuation v κ) ≤ Y := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h₂ : 2^64*sqrt v ≤ κ := by
      have h : sqrt v ≤ v := by nlinarith only [sq_sqrt vp.le,hv]
      linarith only [h,hv,vk]
    change exp (v/2) ≤ κ*Y/(2^64*sqrt v*exp (attenuation v κ))
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul h₂ h₁ (by positivity) kp.le]
  · apply rare hp hη t
    apply ht.trans (Nat.floor_mono _)
    obtain ⟨_,acc,hm⟩ := precision ep hp.1 fine
    rw [min_eq_left hm]
    have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
    have big : Y ≤ κ*(p.n:ℝ) := by
      by_cases h : (p.n:ℝ) < Y
      · exact (le_of_not_gt fun z => room ⟨h,z⟩).trans (le_mul_of_one_le_right kp.le n1)
      · exact (le_of_not_gt h).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have h43 : (2:ℝ)^43 ≤ exp (v/2) := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp]
      norm_num
      linarith only [hv,log_two_lt_d9]
    have h : exp (v/2)*2^43 ≤ κ*(p.n:ℝ) := by
      apply (mul_le_mul_of_nonneg_left h43 (exp_pos _).le).trans
      rw [← exp_add,add_halves]
      exact big
    change exp (v/2) ≤ κ*(log 2-p.ε)*(p.n:ℝ)/2^42
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ log 2-p.ε by linarith only [acc,log_two_gt_d9])
      (mul_pos kp (zero_lt_one.trans_le n1)).le]

lemma proportional (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {x : ℝ} (xn : x ≤ p.n) (xc : x ≤ (p.R/p.γ)^2) (xl : x ≤ 2^91*log (1/sqrt p.ε))
    (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (x/2^99)/2⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases hv : 128 ≤ x/2^91
  · apply exponential hp fine hv (by linarith) (by linarith) (by linarith) hη t
    apply ht.trans (Nat.floor_mono _)
    exact (half_le_self (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))
  · apply zero_miss hp t ht
    rw [div_lt_one (by norm_num),← lt_log_iff_exp_lt (by norm_num)]
    linarith only [hv,log_two_gt_d9]

lemma middle (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : 2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ)) (hc : 2^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < (log (1/sqrt p.ε))^3)
    (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (log (1/sqrt p.ε)/2)⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  apply exponential hp fine _ le_rfl hn hc hη t ht
  have l1 := (precision hp.2.2.1 hp.1 fine).1
  generalize log (1/sqrt p.ε) = L at hc band l1 ⊢
  by_contra! h
  nlinarith only [hc,band,l1,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans l1) h.le 2) (zero_le_one.trans l1)]

end LongTails.Proofs.LogisticNeighbor
