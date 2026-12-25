import LongTails.Proofs.LogisticWordBudget

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.LogisticTargetLoss

namespace LongTails.Proofs.LogisticWord

lemma proportional_scale {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) {x : ℝ} (xn : x ≤ p.n)
    (xc : x ≤ (p.R/p.γ)^2) (xl : x ≤ 2^91*log (1/sqrt p.ε))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ ⌊exp (x/2^99)/2⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases large : 1600 ≤ x/2^91
  · let k := ⌊x/(160*2^91)⌋₊
    have pos : 0 ≤ x/(160*2^91) := by linarith
    have lo : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
    have bound : (k:ℝ) ≤ x/(160*2^91) := Nat.floor_le pos
    apply word_hard hp fine (m:=k+1) (r:=2) (by omega) le_rfl
      (by linarith only [large,xl]) _ (.inl ⟨?_,?_⟩) hη t
    · apply ht.trans
      rw [Nat.add_sub_cancel]
      refine le_trans (Nat.floor_mono (show exp (x/2^99)/2 ≤ ((2^k:ℕ):ℝ) from ?_)) (by rw [Nat.floor_natCast])
      push_cast
      have up : x/(160*2^91) < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have e : exp (x/2^99) ≤ (2:ℝ)^(k+1) := by
        rw [← le_log_iff_exp_le (by positivity),log_pow]
        push_cast
        linarith only [up,mul_le_mul_of_nonneg_left log_two_gt_d9.le
          (show 0 ≤ (k:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) k]
      rw [pow_succ (2:ℝ) k] at e; linarith only [e]
    · rw [Nat.add_sub_cancel]; push_cast; linarith only [bound,xl]
    · exact_mod_cast (by linarith only [bound,large,xn] : 2*((k:ℝ)+1) ≤ (p.n:ℝ))
    · push_cast; linarith only [bound,large,xc]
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
  have e : exp (x/2^99) ≤ 2^10 := by
    rw [← exp_log (show (0:ℝ) < 2^10 by positivity), log_pow]
    exact exp_le_exp.mpr (by norm_num; linarith only [large, log_two_gt_d9])
  have room : x*x ≤ (p.R/p.γ)^2*(p.n:ℝ) := mul_le_mul xc xn (by linarith) (sq_nonneg _)
  have wide : (1/2)*((p.R/p.γ)^2*(p.n:ℝ)) ≤ (log 2-p.ε)*((p.R/p.γ)^2*(p.n:ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [acc,log_two_gt_d9]) (by positivity)
  have sq := mul_self_le_mul_self (by positivity) x0
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [e, room, wide, sq]

lemma extra {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) (t base : ℕ)
    (old : t ≤ base → ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let d := (p.n:ℕ)/4
    let Y := min (κ/(p.n:ℝ)) (exp (L/(1000*d)))
    t ≤ max base (if 100 ≤ Y then ⌊Y/20⌋₊^d else 0) →
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  intro κ L d Y h
  rcases le_max_iff.mp h with h|h
  · exact old h
  split at h
  case isFalse => exact old (h.trans (Nat.zero_le _))
  rename_i hy
  let r := ⌊Y/20⌋₊
  let A := exp (L/50)
  have n5 := hp.1
  have ep : 0 < p.ε := hp.2.2.1
  have np : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hd : 1 ≤ d := by unfold d; omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have yp : 0 < Y := by linarith
  have hr : 2 ≤ r := Nat.le_floor (by push_cast; linarith)
  have ru : (r:ℝ) ≤ Y/20 := Nat.floor_le (by positivity)
  have dn : 4*d ≤ (p.n:ℕ) := by unfold d; omega
  have cy : 4*(d:ℝ)*Y ≤ κ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast dn : 4*(d:ℝ) ≤ (p.n:ℝ)) yp.le).trans
      ((le_div_iff₀ np).mp (min_le_left _ _))
  have pow : Y^(10*d) ≤ A := calc
    _ ≤ exp (L/(1000*d))^(10*d) := by gcongr; exact min_le_right _ _
    _ ≤ A := by
      rw [← exp_nat_mul]; unfold A; apply exp_le_exp.mpr; push_cast
      have l : 1 ≤ L := (precision ep n5 fine).1
      field_simp
      linarith
  have a : 2^44 ≤ A := calc
    _ ≤ (100:ℝ)^10 := by norm_num
    _ ≤ Y^(10*d) := by
      exact (pow_le_pow_left₀ (by norm_num) hy 10).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    _ ≤ _ := pow
  have j : ((r^d:ℕ):ℝ) ≤ A := by
    push_cast
    exact (pow_le_pow_left₀ (by positivity) (by linarith : (r:ℝ) ≤ Y) d).trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ Y) (by omega : d ≤ 10*d)).trans pow)
  apply plan_hard hp fine (by omega : 2 ≤ 2*d) a (scale_eq (by positivity)) j
    (alternating_plan hd hy hr ru cy pow) (.inl ⟨by omega,?_⟩) hη t h
  change _ ≤ κ; push_cast; nlinarith

end LongTails.Proofs.LogisticWord
