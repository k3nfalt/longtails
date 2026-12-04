import LongTails.Proofs.SeparableLogisticIsotonic.CutTransfer

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutNormalize

open CutTree CutIteration

lemma dyadic {x:ℝ} (x1:1≤x) : ∃k:ℕ,(2:ℝ)^k≤x ∧ x<2*(2:ℝ)^k ∧ (k:ℝ)≤2*Real.log x := by
  have lp:0<Real.log 2:=Real.log_pos (by norm_num)
  have ln:0≤Real.log x:=Real.log_nonneg x1
  let k:=⌊Real.log x/Real.log 2⌋₊
  have kl:(k:ℝ)≤Real.log x/Real.log 2:=Nat.floor_le (div_nonneg ln lp.le)
  have kr:Real.log x/Real.log 2<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have m: (k:ℝ)*Real.log 2≤Real.log x:=(le_div_iff₀ lp).mp kl
  have n: Real.log x<((k:ℝ)+1)*Real.log 2:=(div_lt_iff₀ lp).mp kr
  refine ⟨k,?_,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le x1)).mp
    simpa only [Real.log_pow] using m
  · apply (Real.log_lt_log_iff (zero_lt_one.trans_le x1) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow];linarith only [n,show ((k:ℝ)+1)*Real.log 2=(k:ℝ)*Real.log 2+Real.log 2 by ring]
  have lo:(1:ℝ)/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  nlinarith only [m,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) k)]

lemma geometric {c l g D u:ℝ} (J:ℕ) (c1:1≤c) (l1:1≤l) (g1:8≤g) (D1:1≤D)
    (room:64*D≤c) (time:24*Real.log c≤D) (slope:g*c≤64*D*l)
    (up:0<u) (ut:u≤1/16) (stiffness:32*l≤c*u^2)
    (reserve1:12*(2*c)≤Real.exp (g/8)) (reserve2:64*(2*c)≤Real.exp (g/2))
    (reserve3:(2*c+5)^2≤Real.exp g) (cells:(2*c)*Real.exp l<(2:ℝ)^(J+1)) :
    let M:=Real.exp (4*g*Real.log c)
    let B:=2*((⌈2*c⌉₊:ℝ)+1)*((J:ℝ)+2)^2
    let R:=8*c*Real.exp (512*D*l/c*u+2*Real.log c*Real.log (8*B))
    W (Real.exp l) c≤R*W (M*Real.exp l) (c-D) := by
  intro M B R
  let C:=2*c
  obtain ⟨k,kl,kr,ks⟩:=dyadic (x:=c/(64*D)) ((one_le_div (by positivity)).mpr room)
  let b:=(2:ℝ)^k
  have bp:0<b:=by dsimp only [b];positivity
  have b1:1≤b:=one_le_pow₀ (by norm_num)
  have cp:0<c:=zero_lt_one.trans_le c1
  have l0:0≤l:=zero_le_one.trans l1
  have D0:0<D:=zero_lt_one.trans_le D1
  have lim:b*(64*D)≤c:=(le_div_iff₀ (by positivity)).mp kl
  have lim':c<2*b*(64*D):=(div_lt_iff₀ (by positivity)).mp kr
  have kd:(k:ℝ)≤2*Real.log c:= by
    apply ks.trans
    have pc:0<c/(64*D):=by positivity
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log pc
    exact div_le_self cp.le (by linarith only [D1])
  let f:=c/b
  let s:=(l-g)/b
  have gb:g*b≤l:=by
    have t:=mul_le_mul_of_nonneg_left lim (show 0≤g by linarith only [g1])
    by_contra! bad
    nlinarith only [t,slope,mul_lt_mul_of_pos_right bad (show 0<64*D by positivity)]
  have g_l:g≤l:=(by simpa only [mul_one] using mul_le_mul_of_nonneg_left b1 (show 0≤g by linarith only [g1]):g≤g*b).trans gb
  have s0:0≤s:=div_nonneg (sub_nonneg.mpr g_l) bp.le
  have tf:g+s*b=l:=by dsimp only [s];field_simp;ring
  have fk:64*D≤f:=(le_div_iff₀ bp).mpr (by linarith only [lim,mul_comm b (64*D)])
  have cost:26+2*(D+12*(k:ℝ))≤f:=by linarith only [kd,time,fk,D1]
  have cap:c+5*k≤C:=by dsimp only [C];linarith only [kd,time,room,D1]
  have gb':(g+s)*b≤2*l:=by nlinarith only [gb,tf,g1]
  have inv:1+1/u≤2/u:=by field_simp;linarith only [ut]
  have sqcost:(1+1/u)^2≤(2/u)^2:=by gcongr
  have ffit:4*(g+s)*(1+1/u)^2≤f:=by
    apply (le_div_iff₀ bp).mpr
    have base:4*(g+s)*(1+1/u)^2*b≤8*l*(2/u)^2:=by
      calc
        _=4*((g+s)*b)*(1+1/u)^2:=by ring
        _≤4*(2*l)*(2/u)^2:=by gcongr
        _=_:=by ring
    apply base.trans
    rw [div_pow,mul_div_assoc',div_le_iff₀ (sq_pos_of_pos up)]
    nlinarith only [stiffness]
  have original:=iterate k J c1 cap (show b*f≤c by dsimp only [f];field_simp;linarith)
    cost D0.le g1 s0 up ut ffit reserve1 reserve2 reserve3 (by change C*Real.exp (g+s*b)<_;rw [tf];exact cells)
  change W (Real.exp (g+s*b)) c≤(4*C*Real.exp (2*(g+s)*u)*(8*B)^k)*W (Real.exp (2*g*k)*Real.exp (g+s*b)) (c-D) at original
  rw [tf] at original
  apply original.trans
  apply mul_le_mul _ _ (Nat.cast_nonneg _) (by dsimp only [R];positivity)
  · have B1:1≤B:=by
      dsimp only [B]
      have t:=Nat.cast_nonneg (α:=ℝ) ⌈2*c⌉₊
      have v:=Nat.cast_nonneg (α:=ℝ) J
      nlinarith only [t,v,sq_nonneg (J:ℝ),mul_nonneg t (sq_nonneg ((J:ℝ)+2))]
    have Rb:0<8*B:=by linarith
    have n8:0≤Real.log (8*B):=Real.log_nonneg (by linarith)
    have charge:(g+s)*c≤256*D*l:=by
      calc
        _ ≤ (g+s)*(2*b*(64*D)):=by gcongr
        _ = ((g+s)*b)*(128*D):=by ring
        _ ≤ (2*l)*(128*D):=by gcongr
        _=_:=by ring
    have charge':2*(g+s)≤512*D*l/c:=(le_div_iff₀ cp).mpr (by linarith only [charge,show 2*(g+s)*c=2*((g+s)*c) by ring])
    have expr:(8*B)^k=Real.exp ((k:ℝ)*Real.log (8*B)):=by rw [Real.exp_nat_mul,Real.exp_log Rb]
    dsimp only [R,C]
    rw [expr,mul_assoc (4*(2*c)),←Real.exp_add,show 4*(2*c)=8*c by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right charge' up.le,mul_le_mul_of_nonneg_right kd n8]
  · apply mono (by positivity) _ (by linarith only [D0,room]) le_rfl
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp only [M];apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left kd (show 0≤g by linarith only [g1])]

end LongTails.Proofs.SeparableLogisticIsotonic.CutNormalize
