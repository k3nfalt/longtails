import LongTails.Proofs.SeparableLogisticIsotonic.CutRecurse

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutLiquid

open LogisticRenewal.Thermal CutTree CutRuler

lemma liquid {s u V:ℝ} (floor:8≤s) (up:0<u) (uc:u≤1/16) (room:2*s*(1+1/u)^2≤V) :
    Real.exp s≤4*Real.exp (2*s*u)*W (Real.exp s) V := by
  let b:=2*Real.exp u
  have z:0<s:=by linarith
  have ep:=Real.exp_pos u
  have b2:2<b:=by dsimp [b];linarith only [Real.add_one_le_exp u,up]
  have bp:0<b:=by linarith
  have lo:1/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have logb:Real.log b=Real.log 2+u:=by dsimp only [b];rw [Real.log_mul (by norm_num) ep.ne',Real.log_exp]
  have lp:0<Real.log b:=by linarith
  let j:=⌊s/Real.log b⌋₊
  have jp:(j:ℝ)≤s/Real.log b:=Nat.floor_le (div_nonneg z.le lp.le)
  have jm:s/Real.log b<(j:ℝ)+1:=Nat.lt_floor_add_one _
  have jl:(j:ℝ)≤2*s:=by
    apply jp.trans
    rw [div_le_iff₀ lp]
    nlinarith only [mul_le_mul_of_nonneg_left lo z.le,mul_pos z up,congrArg (fun x=>x*s) logb]
  have cap:b^j≤Real.exp s:=by
    apply (Real.log_le_log_iff (pow_pos bp _) (Real.exp_pos _)).mp
    simpa only [Real.log_exp,Real.log_pow] using (le_div_iff₀ lp).mp jp
  have fit:(j:ℝ)*(1+1/(b-2))^2≤V:=by
    apply le_trans _ room
    have ub:u≤b-2:=by dsimp [b]; linarith only [Real.add_one_le_exp u,up]
    gcongr
  have ret:=supply b2 cap fit
  have gene:(2:ℝ)^j-1≤W (Real.exp s) V:=by
    have ok:1≤(2:ℕ)^j:=one_le_pow₀ (by decide)
    dsimp [W];exact_mod_cast ret
  have jone:1≤j:=by
    apply Nat.le_floor
    rw [Nat.cast_one,one_le_div lp]
    linarith only [floor,logb,uc,Real.log_two_lt_d9]
  have p2:2≤(2:ℝ)^j:=by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) jone
  have out:(2:ℝ)^j≤2*W (Real.exp s) V:=by linarith only [p2,gene]
  have power:Real.exp s≤(2:ℝ)^j*(2*Real.exp (2*s*u)):=by
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
    have h: s<((j:ℝ)+1)*Real.log b:=(div_lt_iff₀ lp).mp jm
    have uj:=mul_le_mul_of_nonneg_right jl up.le
    have extra:(j:ℝ)+1≤2*s:=by
      have bounds:=jp
      by_cases h:s/Real.log b+1≤2*s
      · linarith only [h,bounds]
      have upr:3/5≤Real.log b:=by linarith only [logb,up,Real.log_two_gt_d9]
      have jprice: (j:ℝ)*(3/5)≤s:=(mul_le_mul_of_nonneg_left upr (Nat.cast_nonneg _)).trans ((le_div_iff₀ lp).mp jp)
      linarith only [jprice,floor]
    nlinarith only [h,congrArg (fun x=>((j:ℝ)+1)*x) logb,mul_le_mul_of_nonneg_right extra up.le]
  exact power.trans ((mul_le_mul_of_nonneg_right out (by positivity)).trans_eq (by ring))

end LongTails.Proofs.SeparableLogisticIsotonic.CutLiquid
