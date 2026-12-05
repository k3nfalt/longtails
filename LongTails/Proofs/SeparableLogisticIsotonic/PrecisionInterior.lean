import LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow
import LongTails.Proofs.SeparableLogisticIsotonic.CutWidth

namespace LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior
open LongTails.Algorithms.SeparableLogisticContactStep
open LogisticRenewal.Thermal

lemma trial {n C ε V:ℝ} (nn:1≤n) (cp:1≤C) (ep:0<ε) (nv:n≤V)
    (hit:C≤V*ε*(envelope (131072*V) C:ℝ)): scale n C ε≤2*V := by
  have vp:0<V:=zero_lt_one.trans_le (nn.trans nv)
  obtain same|⟨_,low⟩:=(Balance.crossing nn cp ep).2.2
  · rw [same];linarith only [nv,vp]
  by_contra! bad
  have vh:V≤scale n C ε/2:=by linarith only [bad]
  exact (hit.trans (CutDyadic.weighted_mono vp vh ep (zero_le_one.trans cp))).not_gt low

lemma upper_scale {n z C ε H:ℝ} (eq:z=Real.log n) (size:100000≤z) (floor:32*z≤C)
    (nn:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1):
    scale n C ε≤8*C*H*Real.exp (16*z*Real.sqrt (8*z/C)) := by
  let Y:=8*z
  let u:=2*Real.sqrt (Y/C)
  let b:=2+u
  let V:=4*C*H*Real.exp (Y*u)
  have cp:1≤C:=by linarith only [size,floor]
  have cpos:=zero_lt_one.trans_le cp
  have zp:0<z:=by linarith only [size]
  have yp:0<Y:=mul_pos (by norm_num) zp
  have up:0<u:=mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos yp cpos))
  have us:u≤1:=by
    have le:Real.sqrt (Y/C)≤1/2:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/2)).mp
      rw [Real.sq_sqrt (div_nonneg yp.le cpos.le),div_le_iff₀ cpos];dsimp only [Y];linarith only [floor]
    dsimp only [u];linarith only [le]
  have h1:=nn.trans nh
  have hp:=zero_lt_one.trans_le h1
  have logH:=Real.log_le_log hp cap;rw [Real.log_pow,←eq] at logH;push_cast at logH
  let j:=⌈Real.log (2*H)/Real.log 2⌉₊
  obtain ⟨lo,hi,dj⟩:=CutWidth.dyadic_cover (x:=2*H) (by linarith only [h1])
  change 2*H≤(2:ℝ)^j at lo
  change (2:ℝ)^j≤2*(2*H) at hi
  change (j:ℝ)≤2*Real.log (2*H)+1 at dj
  rw [Real.log_mul (by norm_num) hp.ne'] at dj
  have jy:(j:ℝ)≤Y:=by dsimp only [Y];linarith only [dj,logH,size,Real.log_two_lt_d9]
  have charge:(j:ℝ)*(1+1/(b-2))^2≤C:=by
    have id:u^2*C=4*Y:=by dsimp only [u];rw [mul_pow,Real.sq_sqrt (div_nonneg yp.le cpos.le)];field_simp;norm_num
    have h: Y*(1+1/u)^2*u^2=Y*(1+u)^2:=by field_simp;ring
    have sq:=pow_le_pow_left₀ (show 0≤1+u by linarith only [up]) (show 1+u≤2 by linarith only [us]) 2
    rw [show b-2=u by dsimp only [b];ring]
    apply (mul_le_mul_of_nonneg_right jy (sq_nonneg _)).trans
    apply le_of_mul_le_mul_right (a:=u^2) _ (sq_pos_of_pos up);nlinarith only [h,id,mul_le_mul_of_nonneg_left sq yp.le]
  have exp1:1≤Real.exp (Y*u):=Real.one_le_exp_iff.mpr (mul_nonneg yp.le up.le)
  have hv: C*H≤V:=by dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_left exp1 (mul_pos cpos hp).le,mul_pos cpos hp]
  have hh:H≤C*H:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right cp hp.le
  have vp:=hp.trans_le (hh.trans hv)
  have amp:b^j≤131072*V:=by
    have base:b≤2*Real.exp u:=by dsimp only [b];linarith only [Real.add_one_le_exp u,up]
    have p:=pow_le_pow_left₀ (show 0≤b by dsimp only [b];linarith only [up]) base j
    rw [mul_pow,←Real.exp_nat_mul] at p
    have le:=mul_le_mul hi (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right jy up.le)) (Real.exp_pos _).le (by positivity)
    have c:=mul_le_mul_of_nonneg_right hh (Real.exp_pos (Y*u)).le
    change _≤131072*(4*C*H*Real.exp (Y*u));nlinarith only [p,le,c,mul_pos (mul_pos cpos hp) (Real.exp_pos (Y*u))]
  have cnt:=CutRuler.supply (b:=b) (by dsimp only [b];linarith only [up]) amp charge
  have one:1≤(2:ℕ)^j:=one_le_pow₀ (by decide)
  have cnt':(2:ℝ)^j-1≤(envelope (131072*V) C:ℝ):=by exact_mod_cast cnt
  have eh:H≤(envelope (131072*V) C:ℝ):=by linarith only [cnt',lo,h1]
  have hit:C≤V*ε*(envelope (131072*V) C:ℝ):=by
    have h:=mul_le_mul (mul_le_mul_of_nonneg_right hv ep.le) eh hp.le (mul_pos vp ep).le
    have id':C*H*ε*H=C:=by rw [show C*H*ε*H=C*(H^2*ε) by ring,acc,mul_one]
    rwa [id'] at h
  have tr:=trial nn cp ep (nh.trans (hh.trans hv)) hit
  convert tr using 1
  dsimp only [V,Y,u];ring_nf

lemma sufficient {n z C ε H y:ℝ} (eq:z=Real.log n) (size:100000≤z) (floor:32*z≤C)
    (nn:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1) (yp:0<y) :
    let F:=8*C*Real.exp (16*z*Real.sqrt (8*z/C))
    n*(y^5*z)*F≤H → H*(y*z)*F≤n^2 → ResourceWindow.valid n ε z C y := by
  intro F time space
  have zp:0<z:=by linarith only [size]
  have np:=zero_lt_one.trans_le nn
  have hp:=np.trans_le nh
  have h:=upper_scale eq size floor nn ep nh cap acc
  let h0:=scale n C ε
  have hu:h0≤F*H:=by dsimp only [F];change h0≤_ at h;linarith only [h]
  refine ⟨?_,?_,?_⟩
  · change h0*y*z≤n^2
    nlinarith only [mul_le_mul_of_nonneg_right hu (mul_pos yp zp).le,space]
  · change h0*ε*n*(y^5*z)≤1
    have q:=mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_pos ep np).le (mul_nonneg (pow_nonneg yp.le 5) zp.le))
    have t:=mul_le_mul_of_nonneg_right time (mul_pos hp ep).le
    nlinarith only [q,t,acc]
  · have log:=congrArg Real.log acc
    rw [Real.log_mul (pow_pos hp 2).ne' ep.ne',Real.log_pow,Real.log_one] at log
    have lim:=Real.log_le_log hp cap
    rw [Real.log_pow,←eq] at lim;push_cast at lim log
    linarith only [log,lim,size]

end LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior
