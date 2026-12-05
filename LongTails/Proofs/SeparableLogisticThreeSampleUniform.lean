import LongTails.Proofs.SeparableLogisticThreeSampleProfile

namespace LongTails.Proofs.SeparableLogisticThreeSampleUniform

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma hard {p : Params} (I : Instance p) (rp : 0 < p.R) (gp : 0 < p.γ) (ep : 0 < p.ε)
    (eu : p.ε < log 2) (hn : (p.n:ℕ) = 3) {η : ℝ} (step : 0 < η) (t : ℕ) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let F := H/c
    33/4+1/10^6 ≤ c → c ≤ max H (H^2/exp 100) →
    t ≤ ⌊c*min H (c*(1+log (max 1 F)))/exp (10^11*exp (2*10^31))⌋₊ →
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c H F threshold upper cap
  let D := 10^10*exp (2*(10:ℝ)^31)
  let A := min c H
  let Q := c*min H (c*(1+log (max 1 F)))
  have hh : 0 < H := one_div_pos.mpr (sqrt_pos.mpr ep)
  have cp : 0 < c := sq_pos_of_pos (div_pos rp gp)
  have fp : 0 < F := div_pos hh cp
  have ap : 0 < A := lt_min cp hh
  have dlarge : 10^6 ≤ D := by dsimp only [D]; linarith only [add_one_le_exp (2*(10:ℝ)^31)]
  have den : 10^11*exp (2*(10:ℝ)^31)=10*D := by dsimp only [D]; ring
  change t ≤ ⌊Q/exp (10^11*exp (2*(10:ℝ)^31))⌋₊ at cap
  rw [den] at cap
  have lz : 0 ≤ log (max 1 F) := log_nonneg (le_max_left ..)
  have qpos : 0 < Q := mul_pos cp (lt_min hh (mul_pos cp (by linarith only [lz])))
  have cheap : (10:ℝ)^102 ≤ exp (10*D) := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow,log_exp]; norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),dlarge]
  by_cases deep : c*exp 100 ≤ A^2 ∧ D ≤ log A
  · apply SeparableLogisticThreeSampleProfile.hard I rp gp ep eu step t
    unfold SeparableLogisticThreeSampleProfile.count
    dsimp only
    rw [ite_eq_left ⟨hn,deep⟩]
    exact cap.trans (Nat.floor_mono (div_le_div_of_nonneg_left qpos.le (by norm_num) cheap))
  have trivial (q : Q < exp (10*D)) : ∃ E : Instance p, p.ε < loss E.val ((stoppedStep E.val η)^[t] 0) := by
    have f : ⌊Q/exp (10*D)⌋₊=0 := Nat.floor_eq_zero.mpr ((div_lt_one (exp_pos _)).mpr q)
    have z : t=0 := Nat.eq_zero_of_le_zero (f ▸ cap)
    subst t
    exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩
  by_cases high : H < c
  · have a : A=H := min_eq_right high.le
    have hc : c ≤ H^2/exp 100 := (le_max_iff.mp upper).resolve_left (not_le.mpr high)
    have term : c*exp 100 ≤ A^2 := a ▸ (le_div_iff₀ (exp_pos _)).mp hc
    have limited : log H < D := lt_of_not_ge (fun h => deep ⟨term,a ▸ h⟩)
    have bound : c ≤ H^2 := hc.trans (div_le_self (sq_nonneg H) (one_le_exp_iff.mpr (by norm_num)))
    apply trivial
    have le : Q ≤ H^3 := by
      have z := mul_le_mul_of_nonneg_left (min_le_left H (c*(1+log (max 1 F)))) cp.le
      dsimp only [Q]; nlinarith only [z,mul_le_mul_of_nonneg_right bound hh.le]
    apply le.trans_lt
    apply (log_lt_log_iff (pow_pos hh _) (exp_pos _)).mp
    rw [log_pow,log_exp]; norm_num only [Nat.cast_ofNat]; linarith only [limited,dlarge]
  have ch : c ≤ H := le_of_not_gt high
  have eq : A=c := min_eq_left ch
  have f1 : 1 ≤ F := (one_le_div cp).mpr ch
  have L : log c < D := by
    by_contra! h
    have c100 : exp 100 ≤ c := (le_log_iff_exp_le cp).mp (by linarith only [h,dlarge])
    apply deep
    rw [eq]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left c100 cp.le],h⟩
  have qle : Q ≤ c^2*(1+log F) := by
    dsimp only [Q]; rw [max_eq_right f1]
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_right H (c*(1+log F))) cp.le]
  by_cases far : 16384 ≤ log F ∧ log c ≤ F
  · have hsc : p.ε*(c*F)^2=1 := by
      have id : c*F=H := by dsimp only [F]; field_simp
      rw [id]; dsimp only [H]; rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
    apply SeparableLogisticThreeSampleFar.hard I rp gp ep eu hn rfl threshold cp fp hsc far.1 far.2 step t
    have p0 : (t:ℝ) ≤ Q/10^102 := (Nat.cast_le.mpr cap).trans ((Nat.floor_le (div_nonneg qpos.le (exp_pos _).le)).trans
      (div_le_div_of_nonneg_left qpos.le (by norm_num) cheap))
    nlinarith only [p0,qle,mul_le_mul_of_nonneg_left far.1 (sq_nonneg c),sq_nonneg c]
  apply trivial
  have ld : log F ≤ D := by
    by_cases b : 16384 ≤ log F
    · have small : F < log c := lt_of_not_ge (fun h=>far ⟨b,h⟩)
      linarith only [log_le_sub_one_of_pos fp,small,L]
    · linarith only [lt_of_not_ge b,dlarge]
  have cle : c^2 ≤ exp (2*D) := by
    apply (log_le_log_iff (sq_pos_of_pos cp) (exp_pos _)).mp
    rw [log_pow,log_exp,Nat.cast_ofNat]; linarith only [L]
  have sum : 1+log F ≤ exp D := by linarith only [ld,add_one_le_exp D]
  have mul := mul_le_mul cle sum (by linarith only [log_nonneg f1] : 0 ≤ 1+log F) (exp_pos _).le
  rw [←exp_add] at mul
  exact qle.trans_lt (mul.trans_lt (exp_lt_exp.mpr (by linarith only [dlarge])))

end LongTails.Proofs.SeparableLogisticThreeSampleUniform
