import LongTails.Proofs.SeparableLogisticIsotonic.CutThreeHalves

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutPointwise

open LongTails.Algorithms.SeparableLogisticContactStep CutTree CutTransfer CutNormalize CutThreeHalves

lemma scales {n ε t:ℝ} (np:1≤n) (ep:0<ε) (size:1000000≤t) (nz:Real.log n=t^4)
    (room:131072*scale n (t^6) ε≤n^2):
    let z:=t^4
    let c:=t^6
    let D:=100*z/RadixReserve.width z c
    let a:=Real.log t
    let T:=4000*a^2 + 1000000*t/(1+a/4)
    scale n (c-D) ε ≤ 2*Real.exp T*scale n c ε := by
  intro z c D a T
  let g:=128*a
  let u:=8/t
  let l:=Real.log (131072*scale n c ε)
  let J:=⌈4*z⌉₊
  let B:=2*((⌈2*c⌉₊:ℝ)+1)*((J:ℝ)+2)^2
  let R:=8*c*Real.exp (512*D*l/c*u+2*Real.log c*Real.log (8*B))
  let M:=Real.exp (4*g*Real.log c)
  have t1:1≤t:=by linarith only [size]
  have t0:=zero_lt_one.trans_le t1
  have z1:1≤z:=one_le_pow₀ t1
  have c1:1≤c:=one_le_pow₀ t1
  have cp:=zero_lt_one.trans_le c1
  have zp:=zero_lt_one.trans_le z1
  have a1:1≤a:=by apply (Real.le_log_iff_exp_le t0).mpr;linarith only [Real.exp_one_lt_d9,size]
  have atBound:a≤t-1:=Real.log_le_sub_one_of_pos t0
  have up:0<u:=div_pos (by norm_num) t0
  have ut:u≤1/16:=(div_le_iff₀ t0).mpr (by linarith only [size])
  obtain ⟨band,_,big,wz,g1,D1,dc,time,slope,price,res1,res2,res3⟩:=bounds size
  change RadixReserve.width z c=1+a/4 at wz
  change 10000000000≤z at big
  change 2147483648*z≤c at band
  have wd:D=100*z/(1+a/4):=by dsimp only [D];rw [wz]
  rw [←wd] at D1 dc time slope
  have width:0<1+a/4:=by linarith only [a1]
  have tlog:Real.log c=6*a:=by dsimp [c,a];rw [Real.log_pow];norm_num
  have hn:= (Balance.crossing np c1 ep).1
  change n≤scale n c ε at hn
  have Hpos:0<scale n c ε:=(zero_lt_one.trans_le np).trans_le hn
  have llo:z≤l:=by
    change t^4≤Real.log _
    rw [←nz]
    exact Real.log_le_log (zero_lt_one.trans_le np) (by linarith only [hn,Hpos])
  have lhi:l≤2*z:=by
    have h:=Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<131072) Hpos) room
    simpa only [Real.log_pow,Nat.cast_ofNat,nz] using h
  have ceilJ:4*z≤(J:ℝ):=Nat.le_ceil _
  have lcube:Real.log 2+Real.log c+l<((J:ℝ)+1)*Real.log 2:=by
    have log2:(3:ℝ)/5≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
    have cj:0≤(J:ℝ):=Nat.cast_nonneg _
    nlinarith only [price,lhi,ceilJ,big,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left log2 (show 0≤(J:ℝ)+1 by linarith only [cj])]
  have cells:2*c*Real.exp l<(2:ℝ)^(J+1):=by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_mul (by norm_num) cp.ne',Real.log_exp,Real.log_pow (2:ℝ) (J+1),Nat.cast_add_one]
    exact lcube
  have stiff:32*l≤c*u^2:=by
    rw [show c*u^2=64*z by dsimp [c,u,z];field_simp;ring]
    linarith only [lhi]
  have bound:=geometric J c1 (z1.trans llo) g1 D1 dc time
    (slope.trans (mul_le_mul_of_nonneg_left llo (by positivity))) up ut stiff res1 res2 res3 cells
  have exp1:Real.exp l=131072*scale n c ε:=Real.exp_log (by positivity)
  change W (Real.exp l) c≤R*W (M*Real.exp l) (c-D) at bound
  rw [exp1] at bound
  have cD:1≤c-D:=by linarith only [dc,D1]
  have cd:c-D≤c:=by linarith only [D1]
  have cz:0≤Real.log c:=Real.log_nonneg c1
  have B1:1≤B:=by
    dsimp only [B]
    have i:=Nat.cast_nonneg (α:=ℝ) ⌈2*c⌉₊
    have j:=Nat.cast_nonneg (α:=ℝ) J
    nlinarith only [i,j,sq_nonneg (J:ℝ),mul_nonneg i (sq_nonneg ((J:ℝ)+2))]
  have logB:0≤Real.log (8*B):=Real.log_nonneg (by linarith only [B1])
  have M1:1≤M:=Real.one_le_exp (by positivity)
  have R1:1≤R:=by
    dsimp only [R];apply one_le_mul_of_one_le_of_one_le (by linarith only [c1])
    apply Real.one_le_exp;have lnn:0≤l:=zp.le.trans llo;have dn:0≤D:=zero_le_one.trans D1;positivity
  have scaled:=transfer np ep c1 cD cd M1 R1 bound
  apply scaled.trans
  apply mul_le_mul_of_nonneg_right _ Hpos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · apply Real.exp_le_exp.mpr
    rw [tlog];dsimp only [g,T]
    nlinarith only [sq_nonneg a,div_nonneg (show 0≤1000000*t by positivity) width.le]
  · have ja:(J:ℝ)+2≤7*z:=by
      have jj:=Nat.ceil_lt_add_one (show 0≤4*z by positivity)
      change (J:ℝ)<_ at jj
      linarith only [jj,z1]
    have ca:((⌈2*c⌉₊:ℝ)+1)≤4*c:=by linarith only [Nat.ceil_lt_add_one (show 0≤2*c by positivity),c1]
    have capB:8*B≤t^15:=by
      have bbad:2*((⌈2*c⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤2*(4*c)*(7*z)^2:=by gcongr
      dsimp only [B,c,z] at *
      nlinarith only [bbad,mul_le_mul_of_nonneg_right (show (3136:ℝ)≤t by linarith only [size]) (show 0≤t^14 by positivity)]
    have lb:Real.log (8*B)≤15*a:=by
      have h:=Real.log_le_log (show 0<8*B by linarith only [B1]) capB
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    have rt:512*D*l/c*u≤819200*t/(1+a/4):=by
      calc
        _ ≤ 512*D*(2*z)/c*u:=by gcongr
        _ = 819200*t/(1+a/4):=by rw [wd];dsimp only [c,z,u];field_simp;ring
    have entry:Real.log (8*c)≤9*a:=by
      rw [Real.log_mul (by norm_num) cp.ne',tlog,show (8:ℝ)=2^3 by norm_num,Real.log_pow];push_cast
      linarith only [Real.log_two_lt_d9,a1]
    have hR:Real.log R=Real.log (8*c)+512*D*l/c*u+2*Real.log c*Real.log (8*B):=by
      dsimp only [R];rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp];ring
    apply (Real.log_le_log_iff (zero_lt_one.trans_le R1) (Real.exp_pos _)).mp
    rw [hR,Real.log_exp,tlog]
    dsimp only [T]
    have ab:a≤a^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (show 0≤a by linarith only [a1])]
    have ex:819200*t/(1+a/4)≤1000000*t/(1+a/4):=by gcongr; norm_num
    nlinarith only [entry,rt,lb,mul_le_mul_of_nonneg_left lb (show 0≤a by linarith only [a1]),ex,ab,sq_nonneg a]

end LongTails.Proofs.SeparableLogisticIsotonic.CutPointwise
