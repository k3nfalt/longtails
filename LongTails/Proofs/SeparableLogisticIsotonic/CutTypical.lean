import LongTails.Proofs.SeparableLogisticIsotonic.CutWidth
import LongTails.Proofs.SeparableLogisticIsotonic.CentralBand

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutTypical

open LogisticRenewal.Thermal CutSlide CutDyadic CutGap CutWidth
open LongTails.Algorithms.SeparableLogisticContactStep

lemma total_width {n ε C E:ℝ} (np:1≤n) (ep:0<ε) (base:100000≤Real.log n)
    (lower:2147483648*Real.log n≤C) (ce:C≤E) (ec:E≤2*C) (lg:Real.log E≤Real.log n/100)
    (acc:5*(-Real.log ε)≤19*Real.log n) :
    let z:=Real.log n
    (idx n ε C C:ℝ)-(idx n ε C E:ℝ)≤2*Real.log (4*E)+32*z*Real.sqrt (8*z/C)+1 := by
  intro z
  let Y:=8*z
  let u:=2*Real.sqrt (Y/C)
  have zp:0<z:=by change 0<Real.log n;linarith only [base]
  have yl:1≤Y:=by dsimp [Y,z];linarith only [base]
  have yp:=zero_lt_one.trans_le yl
  have cpos:0<C:=by linarith only [lower,zp,show z=Real.log n from rfl]
  have c1:1≤C:=by linarith only [lower,base]
  have up:0<u:=by dsimp only [u];positivity
  have y4:4*Y≤C:=by dsimp only [Y,z];linarith only [lower,base]
  have sq:=Real.sq_sqrt (div_nonneg yp.le cpos.le)
  have d: (Real.sqrt (Y/C))^2*C=Y:=by rw [sq,div_mul_cancel₀ _ cpos.ne']
  have small:Real.sqrt (Y/C)≤1/2:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/2)).mp
    rw [sq,div_le_iff₀ cpos];linarith only [y4]
  have ul:u≤1:=by dsimp only [u];linarith only [small]
  have spend:Y*(1+1/u)^2≤C:=by
    have eq:u^2*C=4*Y:=by dsimp only [u];nlinarith only [d]
    have a:0≤1+u:=by positivity
    have b:=pow_le_pow_left₀ a (show 1+u≤2 by linarith only [ul]) 2
    apply (le_of_mul_le_mul_right (a:=u^2) _ (sq_pos_of_pos up))
    have paid:Y*(1+1/u)^2*u^2=Y*(1+u)^2:=by field_simp;ring
    rw [paid];nlinarith only [eq,mul_le_mul_of_nonneg_left b yp.le]
  have e1:=c1.trans ce
  have en:=zero_lt_one.trans_le e1
  have hpos:0<scale n E ε:=(zero_lt_one.trans_le np).trans_le (Balance.crossing np e1 ep).1
  have logs:Real.log (scale n E ε)≤39/10*Real.log n:=by
    rcases CentralBand.crude np e1 ep with same|paid
    · rw [same];linarith only [base]
    · have l:=Real.log_le_log (mul_pos hpos ep) paid
      rw [Real.log_mul hpos.ne' ep.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) en.ne'] at l
      linarith only [l,lg,acc,base,Real.log_two_lt_d9]
  let h:=(2:ℝ)^(idx n ε C E)*n
  have hp:0<h:=mul_pos (by positivity) (zero_lt_one.trans_le np)
  have le:= (price_window np ep c1 ce ec).1
  have hle:h≤scale n E ε:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) le) (zero_le_one.trans np)
  have hl:= (Real.log_le_log hp hle).trans logs
  have bound:2*Real.log (262144*h*E)+1≤Y:=by
    rw [Real.log_mul (by positivity) en.ne',Real.log_mul (by norm_num) hp.ne',show (262144:ℝ)=2^18 by norm_num,Real.log_pow]
    dsimp only [Y,z];push_cast;linarith only [hl,lg,base,Real.log_two_lt_d9]
  have rc:=width np ep c1 c1 ce yl up spend bound
  change (idx n ε C C:ℝ) - (idx n ε C E:ℝ) ≤2*Real.log (4*E)+2*(8*z)*(2*Real.sqrt (8*z/C))+1 at rc
  linarith only [rc]

lemma exceptional {n ε C:ℝ} (np:1≤n) (ep:0<ε) (base:100000≤Real.log n)
    (lower:2147483648*Real.log n≤C) (N D:ℕ) (room:(N+D:ℕ)≤C)
    (lg:Real.log (C+(N+D:ℕ))≤Real.log n/100)
    (acc:5*(-Real.log ε)≤19*Real.log n) (K:ℝ) :
    let z:=Real.log n
    let f:=fun i:ℕ=>(cutoff n (C+i) ε:ℝ)
    ((Finset.range N).filter (fun i=> K+1≤f i-f (i+D))).card*K ≤
      (D:ℝ)*(2*Real.log (4*(C+(N+D:ℕ)))+32*z*Real.sqrt (8*z/C)+1) := by
  intro z f
  have cp:1≤C:=by linarith only [lower,base]
  have band:C+(N+D:ℕ)≤2*C:=by linarith only [room]
  have grow:C≤C+(N+D:ℕ):=le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (actual_band np ep cp le_rfl N D band K).trans (mul_le_mul_of_nonneg_left
    (total_width np ep base lower grow band lg acc) (Nat.cast_nonneg _))

lemma nearby {n ε u v:ℝ} (np:1≤n) (ep:0<ε) (up:1≤u) (lo:u≤v) (hi:v≤2*u) :
    cutoff n v ε≤cutoff n u ε+1 := by
  have a:=price_window np ep up lo hi
  have b:=price_window np ep up (le_refl u) (show u≤2*u by linarith)
  have m:=idx_mono np ep up up lo
  omega

end LongTails.Proofs.SeparableLogisticIsotonic.CutTypical
