import LongTails.Proofs.SeparableLogisticIsotonic.CutLiquid

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutGeometry

open LogisticRenewal.Thermal CutTree CutRecurse CutLiquid

lemma raw {s u c C V:ℝ} (h:8≤s) (cu:0≤c) (ch:c≤C)
    (cut:12*C≤Real.exp (s/8)) (uu:0<u) (up:u≤1/16) (room:2*s*(1+1/u)^2≤V) :
    let a:=Real.exp s
    let b:=Real.sqrt a
    c*a/b+c*b+Real.sqrt ((c*a/b)*(c*a))≤W a V := by
  dsimp only
  rw [←Real.exp_half,show c*Real.exp s/Real.exp (s/2)=c*Real.exp (s/2) by
    rw [mul_div_assoc,←Real.exp_sub];congr 2;ring]
  rw [show c*Real.exp (s/2)*(c*Real.exp s)=(c*Real.exp (3*s/4))^2 by
    rw [mul_pow,sq (Real.exp _),←Real.exp_add];rw [show 3*s/4+3*s/4=s/2+s by ring,Real.exp_add];ring,
    Real.sqrt_sq (mul_nonneg cu (Real.exp_pos _).le)]
  have cmp:Real.exp (s/2)≤Real.exp (3*s/4):=Real.exp_le_exp.mpr (by linarith only [h])
  have w:=liquid h uu up room
  have j:3*C*Real.exp (3*s/4)*(4*Real.exp (2*s*u))≤Real.exp s:=by
    calc
      _ = (12*C)*(Real.exp (3*s/4)*Real.exp (2*s*u)):=by ring
      _ ≤ Real.exp (s/8)*(Real.exp (3*s/4)*Real.exp (2*s*u)):=by gcongr
      _ ≤ _:=by rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp];nlinarith only [mul_le_mul_of_nonneg_left up (show 0≤s by linarith only [h])]
  have u2:3*C*Real.exp (3*s/4)≤W (Real.exp s) V:=by
    apply (mul_le_mul_iff_left₀ (show 0<4*Real.exp (2*s*u) by positivity)).mp
    rw [mul_comm (W _ _) (4*Real.exp (2*s*u))];exact j.trans w
  apply le_trans _ u2
  nlinarith only [mul_le_mul_of_nonneg_left cmp cu,mul_le_mul_of_nonneg_right ch (Real.exp_pos (3*s/4)).le]

lemma room {i:ℕ} {g s f u c D:ℝ} (g0:0≤g) (ratio:4*(g+s)*(1+1/u)^2≤f)
    (minC:(2:ℝ)^i*f≤c) (f0:0≤f) (loss:2*D≤f):
    2*(g+s*2^i)*(1+1/u)^2≤c-D := by
  have hp:1≤(2:ℝ)^i:=one_le_pow₀ (by norm_num)
  have h0:0≤(2:ℝ)^i:=by positivity
  have lim:g+s*2^i≤(2:ℝ)^i*(g+s):=by nlinarith only [mul_le_mul_of_nonneg_right hp g0]
  have F:f≤(2:ℝ)^i*f:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp f0
  nlinarith only [mul_le_mul_of_nonneg_right lim (sq_nonneg (1+1/u)),mul_le_mul_of_nonneg_left ratio h0,loss,F,minC]

end LongTails.Proofs.SeparableLogisticIsotonic.CutGeometry
