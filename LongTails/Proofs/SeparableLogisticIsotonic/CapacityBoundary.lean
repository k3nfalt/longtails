import LongTails.Proofs.SeparableLogisticIsotonic.CapacityInterval
import LongTails.Proofs.SeparableLogisticIsotonic.CutLiquid

namespace LongTails.Proofs.SeparableLogisticIsotonic.CapacityBoundary
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CapacityScale

lemma half {n M z:ℝ} (np:0<n) (mp:0<M) (zp:0<z) :
    n^2 < 2*last n z M*(M*z) := by
  let x:=n/(M*z)
  have den:=mul_pos mp zp
  have xp:0<x:=div_pos np den
  have l2:=Real.log_pos (by norm_num : (1:ℝ)<2)
  have up := Nat.lt_floor_add_one (Real.log x/Real.log 2)
  change Real.log x/Real.log 2 < (index n z M:ℝ)+1 at up
  have bound:x<(2:ℝ)^(index n z M+1):=by
    apply (Real.log_lt_log_iff xp (by positivity)).mp
    rw [Real.log_pow,Nat.cast_add_one]
    exact (div_lt_iff₀ l2).mp up
  have cost: n<(2:ℝ)^(index n z M+1)*(M*z):=(div_lt_iff₀ den).mp bound
  rw [pow_succ] at cost
  unfold last
  nlinarith only [mul_lt_mul_of_pos_right cost np]

lemma quartic {n z ε:ℝ} (np:1≤n) (ze:z=Real.log n) (large:10000000000≤z)
    (ep:0<ε) (accuracy:n^4*ε=1) :
    let v:=z^2
    let t:=last n z v
    t<scale n v ε ∧ n^2≤z^3*Real.exp (24*Real.sqrt z)*profile n ε t v := by
  intro v t
  have nz:=zero_lt_one.trans_le np
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have v1:1≤v:=one_le_pow₀ z1
  have vp:=zero_lt_one.trans_le v1
  obtain ⟨nt,space,_⟩:=rows (v:=v) ze nz large v1 (pow_le_pow_right₀ z1 (by decide : 2≤4)) (by linarith only [v1])
  change n≤t at nt
  change t*v*z≤n^2 at space
  have tp:=nz.trans_le nt
  let h:=scale n v ε
  have hp:=nz.trans_le (Balance.crossing np v1 ep).1
  have credit:=(Balance.crossing np v1 ep).2.1
  have cap:=Balance.cap (A:=131072*h) (C:=v) (by positivity)
  have price:=credit.trans (mul_le_mul_of_nonneg_left cap (mul_pos hp ep).le)
  change v≤h*ε*(131072*h*v) at price
  have cost:(1:ℝ)≤131072*h^2*ε:=by apply le_of_mul_le_mul_right (a:=v) _ vp;nlinarith only [price]
  have beyond:t<h:=by
    by_contra! inside
    have cap:512*h≤n^2:=by
      have enough:512≤v*z:=by nlinarith only [large,mul_le_mul_of_nonneg_right v1 zp.le]
      nlinarith only [space,mul_le_mul_of_nonneg_right inside (mul_nonneg vp.le zp.le),mul_le_mul_of_nonneg_right enough hp.le]
    have square:=pow_le_pow_left₀ (show 0≤512*h by positivity) cap 2
    nlinarith only [mul_le_mul_of_nonneg_right square ep.le,accuracy,cost]
  have cut:=CapacityInterval.saturated np ep v1 beyond
  let s:=Real.log (131072*t)
  let r:=Real.sqrt z
  let u:=4/r
  have rp:0<r:=Real.sqrt_pos.mpr zp
  have sq:r^2=z:=Real.sq_sqrt zp.le
  have r64:64≤r:=by nlinarith only [sq,large,rp]
  have sl:z≤s:=ze ▸ Real.log_le_log nz (by linarith only [nt,tp])
  have d1:1≤v*z:=one_le_mul_of_one_le_of_one_le v1 z1
  have tn:t≤n^2:=by nlinarith only [mul_le_mul_of_nonneg_left d1 tp.le,space]
  have sc:s≤3*z:=by
    have x:=Real.log_le_log tp tn
    rw [Real.log_pow,←ze] at x;push_cast at x
    dsimp only [s];rw [Real.log_mul (by norm_num) tp.ne',show (131072:ℝ)=2^17 by norm_num,Real.log_pow]
    push_cast;linarith only [x,large,Real.log_two_lt_d9]
  have up:0<u:=div_pos (by norm_num) rp
  have lim:u≤1/16:=(div_le_iff₀ rp).mpr (by linarith only [r64])
  have axis:1+1/u≤r/3:=by dsimp only [u];rw [one_div_div];linarith only [r64]
  have left:2*s*(1+1/u)^2≤v:=by
    have pow:=pow_le_pow_left₀ (show 0≤1+1/u by positivity) axis 2
    have both:=mul_le_mul (show 2*s≤6*z by linarith only [sc]) pow (sq_nonneg _) (by positivity)
    change _≤z^2
    nlinarith only [both,mul_nonneg zp.le (sq_nonneg r),congrArg (fun x:ℝ=>z*x) sq,sq_nonneg z]
  have binary:=CutLiquid.liquid (show 8≤s by linarith only [sl,large]) up lim left
  have x:Real.exp s=131072*t:=Real.exp_log (by positivity)
  rw [x] at binary
  change 131072*t≤4*Real.exp (2*s*u)*(envelope (131072*t) v:ℝ) at binary
  have expo:2*s*u≤24*r:=by dsimp only [u];rw [←mul_div_assoc,div_le_iff₀ rp];nlinarith only [sq,sc]
  have bound:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr expo) (Nat.cast_nonneg (α:=ℝ) (envelope (131072*t) v))
  have lag:=half nz vp zp
  change n^2<2*t*(v*z) at lag
  have poly:v*z=z^3:=by dsimp [v];ring
  rw [poly] at lag
  have full:(envelope (131072*t) v:ℝ)/2≤profile n ε t v:=cut.1
  have amount:=mul_le_mul_of_nonneg_left full (Real.exp_nonneg (24*r))
  have one:t≤Real.exp (24*r)*profile n ε t v/2:=by nlinarith only [binary,bound,amount,tp]
  exact ⟨beyond,by nlinarith only [lag,mul_le_mul_of_nonneg_right one (pow_nonneg zp.le 3)]⟩

end LongTails.Proofs.SeparableLogisticIsotonic.CapacityBoundary
