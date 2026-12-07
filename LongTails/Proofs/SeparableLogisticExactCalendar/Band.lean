import LongTails.Proofs.SeparableLogisticExactCalendar.Width
open Real
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired

lemma bandReserve {n r m:ℕ} (rank:r=2*m)(mp:0<m)(large:64≤n)(rn:r≤n)(full:n≤2*r)
    {c:ℝ}(cl:(n:ℝ)^2≤c)(cu:c≤2*(n:ℝ)^2):
    let L:=log (n:ℝ)
    let f:=(1-1/c)/c
    let q:=(1-1/c)*(1-(3*(r:ℝ)-2)/c)
    let K:=⌈log (1/f)/(-log q)⌉₊
    let J:=⌈sqrt ((K:ℝ)*n)⌉₊
    let d:=r-1
    exp (-(n:ℝ)*(2*L+52*sqrt L))≤q^(d*J)*f^d/(128*c):=by
  intro L f q K J d
  let x:ℝ:=n
  let z:=sqrt L
  have x64:(64:ℝ)≤x:=by dsimp only [x];exact_mod_cast large
  have xp:0<x:=by linarith only [x64]
  have rx:(r:ℝ)≤x:=by dsimp only [x];exact_mod_cast rn
  have xr:x≤2*(r:ℝ):=by dsimp only [x];exact_mod_cast full
  have rr:0<(r:ℝ):=by linarith only [xr,xp]
  have r2:(2:ℝ)≤r:=by exact_mod_cast (show 2≤r by omega)
  change x^2≤c at cl
  change c≤2*x^2 at cu
  have xx:=mul_le_mul_of_nonneg_right x64 xp.le
  have cc:64≤c:=by nlinarith only [xx,cl,x64]
  have cp:0<c:=by linarith only [cc]
  have room:8*(r:ℝ)≤c:=by nlinarith only [rx,xx,cl,xp]
  have l1:1≤L:=by
    apply (le_log_iff_exp_le xp).mpr;linarith only [Real.exp_one_lt_d9,x64]
  have lp:0<L:=by linarith only [l1]
  have z1:1≤z:=by dsimp only [z];simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt l1
  have zp:0≤z:=by linarith only [z1]
  have zq:z^2=L:=Real.sq_sqrt lp.le
  have l2:log 2≤L:=log_le_log (by norm_num) (by linarith only [x64] : (2:ℝ)≤x)
  have cL:log c≤log 2+2*L:=by
    have h:=log_le_log cp cu
    rw [log_mul (by norm_num) (by positivity),log_pow] at h
    exact h
  obtain ⟨low,high,fl,lf⟩:=edgeScale r2 cc room
  change (r:ℝ)/c≤ -log q at low
  change -log q≤8*(r:ℝ)/c at high
  obtain ⟨fp,fu,qp,qu,pp,kp,_⟩:=setup rank mp (by linarith only [room,r2]) cc
  change log (1/f)≤2*log c at lf
  change 0< -log q at pp
  have inv:1/(4*x)≤(r:ℝ)/c:=by
    rw [div_le_div_iff₀ (by positivity) cp]
    nlinarith only [cu,mul_le_mul_of_nonneg_left xr xp.le]
  have price:log (1/f)/(-log q)≤24*x*L:=by
    apply (div_le_iff₀ pp).mpr
    have h:=mul_le_mul_of_nonneg_left (inv.trans low) (show 0≤24*x*L by positivity)
    rw [show 24*x*L*(1/(4*x))=6*L by field_simp;ring] at h
    linarith only [lf,cL,l2,h]
  have kk:(K:ℝ)≤25*x*L:=by
    have up:=Nat.ceil_lt_add_one (show 0≤log (1/f)/(-log q) from div_nonneg (log_nonneg ((one_le_div fp).mpr fu.le)) pp.le)
    change (K:ℝ)<_ at up
    nlinarith only [price,up,mul_le_mul_of_nonneg_left l1 xp.le,x64]
  have jj:(J:ℝ)≤6*x*z:=by
    have under:sqrt ((K:ℝ)*x)≤5*x*z:=by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      calc
        (K:ℝ)*x ≤ (25*x*L)*x:=mul_le_mul_of_nonneg_right kk xp.le
        _ = (5*x*z)^2:=by rw [←zq];ring
    have up:=Nat.ceil_lt_add_one (Real.sqrt_nonneg ((K:ℝ)*x))
    change (J:ℝ)<_ at up
    nlinarith only [up,under,mul_le_mul_of_nonneg_left z1 xp.le,x64]
  have dr:(d:ℝ)+1=(r:ℝ):=by exact_mod_cast (show d+1=r by dsimp only [d];omega)
  have dx:(d:ℝ)≤x:=by linarith only [dr,rx]
  have hq:-log q≤8/x:=by
    apply high.trans
    rw [div_le_div_iff₀ cp xp]
    nlinarith only [cl,mul_le_mul_of_nonneg_right rx xp.le]
  have cost:((d*J:ℕ):ℝ)*(-log q)≤48*x*z:=by
    have dJ:((d*J:ℕ):ℝ)≤x*(6*x*z):=by
      rw [Nat.cast_mul];exact mul_le_mul dx jj (Nat.cast_nonneg J) xp.le
    calc
      _ ≤ (x*(6*x*z))*(8/x):=mul_le_mul dJ hq pp.le (by positivity)
      _ = _:=by field_simp;ring
  have fcost: -log f≤log 2+log c:=by
    have h:=log_le_log (by positivity : 0<1/(2*c)) fl
    rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) cp.ne'] at h
    change _≤log f at h;linarith only [h]
  have lf':-log f≤2*L+2:=by linarith only [fcost,cL,Real.log_two_lt_d9]
  have h128:log (128:ℝ)=7*log 2:=by rw [show (128:ℝ)=2^7 by norm_num,log_pow];norm_num
  have start:log (128*c)≤2*L+8:=by rw [log_mul (by norm_num) cp.ne'];linarith only [cL,h128,Real.log_two_lt_d9]
  have df:=mul_le_mul_of_nonneg_left lf' (Nat.cast_nonneg d (α:=ℝ))
  have rowCost: (d:ℝ)*(-log f)+log (128*c)≤2*x*L+4*x*z:=by
    have less:=mul_le_mul_of_nonneg_right (show (d:ℝ)+1≤x by linarith only [dr,rx]) lp.le
    nlinarith only [df,start,less,mul_le_mul_of_nonneg_left z1 xp.le,dx,x64]
  apply (log_le_log_iff (exp_pos _) (div_pos (mul_pos (pow_pos qp _) (pow_pos fp _)) (by positivity))).mp
  rw [log_exp,log_div (by positivity) (by positivity),log_mul (pow_pos qp _).ne' (pow_pos fp _).ne',log_pow,log_pow]
  change -x*(2*L+52*z)≤_
  nlinarith only [cost,rowCost]

lemma bandRate {n r m:ℕ} (rank:r=2*m)(mp:0<m)(large:64≤n)(rn:r≤n)(full:n≤2*r)
    {c ε:ℝ}(cl:(n:ℝ)^2≤c)(cu:c≤2*(n:ℝ)^2)(ep:0<ε)
    (acc:(n:ℝ)*ε≤exp (-(n:ℝ)*(5*log (n:ℝ)/2+64*sqrt (log (n:ℝ))))):
    n^(m-1)≤rate n r m c ε:=by
  let x:ℝ:=n
  let L:=log x
  let z:=sqrt L
  let D:=exp (-x*(2*L+52*z))
  let M:=64*x*c^2
  let E:=x*ε
  have x64:(64:ℝ)≤x:=by dsimp only [x];exact_mod_cast large
  have xp:0<x:=by linarith only [x64]
  have x1:1≤x:=by linarith only [x64]
  have rx:(r:ℝ)≤x:=by dsimp only [x];exact_mod_cast rn
  change x^2≤c at cl
  change c≤2*x^2 at cu
  have xx:=mul_le_mul_of_nonneg_right x64 xp.le
  have cc:64≤c:=by nlinarith only [xx,cl,x64]
  have room:8*(r:ℝ)≤c:=by nlinarith only [xx,cl,rx,xp]
  have cp:0<c:=by linarith only [cc]
  have l1:1≤L:=(le_log_iff_exp_le xp).mpr (by linarith only [Real.exp_one_lt_d9,x64])
  have lp:0<L:=by linarith only [l1]
  have z1:1≤z:=by dsimp only [z];simpa only [sqrt_one] using sqrt_le_sqrt l1
  have zq:z^2=L:=sq_sqrt lp.le
  have zl:z≤L:=by nlinarith only [zq,z1,sq_nonneg (z-1)]
  have Dp:0<D:=exp_pos _
  have Du:D≤1:=exp_le_one_iff.mpr (by nlinarith only [mul_nonneg xp.le (show 0≤2*L+52*z by linarith only [l1,z1])])
  have Mpos:1<M:=by dsimp only [M];nlinarith only [mul_le_mul x1 (show 1≤c^2 from one_le_pow₀ (by linarith)) zero_le_one xp.le]
  have heat:0<log (M/D):=log_pos ((one_lt_div Dp).mpr (Du.trans_lt Mpos))
  have maxC:log c≤3*L:=by
    have comp:=log_le_log cp cu
    rw [log_mul (by norm_num) (by positivity),log_pow] at comp
    change log c≤log 2+2*L at comp
    linarith only [comp,l1,log_two_lt_d9]
  have fee:log (M/D)≤64*x*L:=by
    have ml:log M=6*log 2+L+2*log c:=by
      dsimp only [M,L];rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) xp.ne',log_pow,
        show (64:ℝ)=2^6 by norm_num,log_pow];push_cast;ring
    rw [log_div (by linarith only [Mpos] : M≠0) Dp.ne',ml,show log D= -x*(2*L+52*z) from log_exp _]
    nlinarith only [maxC,log_two_lt_d9,l1,mul_le_mul_of_nonneg_left zl xp.le,mul_le_mul_of_nonneg_right x64 lp.le]
  have lx:L≤x:=by dsimp only [L];linarith only [log_le_sub_one_of_pos xp]
  have overhead:32768*(64*x*L)≤exp (12*x*z):=by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [show 32768*(64*x*L)=(2:ℝ)^21*x*L by ring,
      log_mul (by positivity) lp.ne',log_mul (by positivity) xp.ne',log_pow]
    change (21:ℝ)*log 2+L+log L≤_
    nlinarith only [log_two_lt_d9,log_le_sub_one_of_pos lp,lx,mul_le_mul_of_nonneg_left z1 xp.le,x64]
  have epochs:((n^(m-1):ℕ):ℝ)≤exp (x*L/2):=by
    apply (log_le_iff_le_exp (by positivity : 0<((n^(m-1):ℕ):ℝ))).mp
    rw [Nat.cast_pow,log_pow]
    have half:2*(m-1:ℕ)≤n:=by omega
    have h:2*((m-1:ℕ):ℝ)≤x:=by dsimp only [x];exact_mod_cast half
    change ((m-1:ℕ):ℝ)*L≤_
    nlinarith only [mul_le_mul_of_nonneg_right h lp.le]
  have all:((n^(m-1):ℕ):ℝ)*(32768*E*log (M/D))≤D:=by
    change E≤exp (-x*(5*L/2+64*z)) at acc
    have eco:32768*log (M/D)≤exp (12*x*z):=(mul_le_mul_of_nonneg_left fee (by norm_num)).trans overhead
    calc
      _ = (32768*log (M/D))*(E*((n^(m-1):ℕ):ℝ)):=by ring
      _ ≤ exp (12*x*z)*(exp (-x*(5*L/2+64*z))*exp (x*L/2)):=mul_le_mul eco
        (mul_le_mul acc epochs (Nat.cast_nonneg _) (exp_pos _).le)
        (mul_nonneg (mul_pos xp ep).le (Nat.cast_nonneg _)) (exp_pos _).le
      _ = D:=by dsimp only [D];rw [←exp_add,←exp_add];congr 1;ring
  have spend:n^(m-1)≤⌊D/(32768*E*log (M/D))⌋₊:=Nat.le_floor ((le_div_iff₀ (by dsimp only [E];positivity)).mpr all)
  have use:=atWidth (A:=n) rank mp (by omega:0<n) (by omega) cc room ep D Dp (bandReserve rank mp large rn full cl cu)
  apply le_trans (le_min le_rfl spend) use

end LongTails.Proofs.SeparableLogisticExactCalendar.Paired
