import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentWitness
import LongTails.Proofs.SeparableLogisticIsotonic.RowCapacity

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

lemma thermal {n L c ε:ℝ} (h:ThermalInputs L c) (nBig:10*c≤n) (many:20*Real.log L≤n) (ep:0<ε)
    (ell:L=Real.log (1/(2*n*ε))) (small:Real.log n≤2*c*Real.log L) :
    let v:=slack L c
    let d:=degree L c
    let r:=(d:ℝ)+2
    let b:=clock L c
    let t:=horizon L c
    let a:=v/(16*c)
    let f:=a/r
    let D:=1/(64*c)
    let S:=-Real.log ε
    let δ:=32*n^2*ε*((t:ℝ)+4)^2*S/f
    0<δ ∧ 1≤S ∧ 4*δ≤Real.exp (-(b:ℝ))*f^d*D ∧
      f*δ=32*n^2*ε*((t:ℝ)+4)^2*S ∧ n^2*ε*((t:ℝ)+4)*c≤1 ∧
      16*(6+Real.log ((t:ℝ)+1))≤(n-1)*c := by
  intro v d r b t a f D S δ
  let z:=Real.log L
  let Q:=Real.log z
  obtain ⟨zz,zq,v1,vc,d2,dl,du,k1,kb,bt,blo,lc⟩:=thermalGeometry h
  change 1024≤z at zz
  change 32*Q≤z at zq
  change (d:ℝ)+4+v≤c at dl
  change (b:ℝ)≤L-64*c*z at bt
  change 1≤v at v1
  change Real.log c≤z at lc
  change Real.log n≤2*c*z at small
  have cm:=h.margin
  have lp:=h.positive
  have zp:=h.logPos
  have cp:0<c:=by linarith
  have np:0<n:=by linarith only [nBig,cp]
  have n1:1≤n:=by linarith only [nBig,cm]
  have dc:(d:ℝ)≤c:=by linarith only [dl,v1]
  have csz:64*c*z+4*z+16≤L:=by
    nlinarith only [h.room,mul_le_mul_of_nonneg_right cm zp.le,zz]
  have acc:S=L+Real.log 2+Real.log n:=by
    dsimp only [S];rw [ell,one_div,Real.log_inv,Real.log_mul (by positivity) ep.ne',Real.log_mul (by norm_num) np.ne'];ring
  have L1:1≤L:=by linarith only [csz,zz,mul_nonneg cp.le zp.le]
  have s1:1≤S:=by linarith only [acc,L1,Real.log_nonneg n1,Real.log_two_gt_d9]
  have sp:=zero_lt_one.trans_le s1
  have sL:S≤2*L:=by nlinarith only [acc,small,csz,zp,mul_nonneg cp.le zp.le,Real.log_two_lt_d9]
  have ls:Real.log S≤z+1:=by
    have lg:=Real.log_le_log sp sL
    rw [Real.log_mul (by norm_num) lp.ne'] at lg;linarith only [lg,Real.log_two_lt_d9]
  have nt: Real.log (n^2*ε)=Real.log n-L-Real.log 2:=by
    rw [Real.log_mul (sq_pos_of_pos np).ne' ep.ne',Real.log_pow];dsimp only [S] at acc;push_cast;linarith only [acc]
  have rp:0<r:=by dsimp only [r];positivity
  have rc:r≤c:=by dsimp only [r];linarith only [dl,v1]
  have vp:=zero_lt_one.trans_le v1
  have ap:0<a:=div_pos vp (by positivity)
  have fp:0<f:=div_pos ap rp
  have dp:0<D:=one_div_pos.mpr (by positivity)
  have fd:-Real.log f≤3*z:=by
    dsimp only [f,a];rw [Real.log_div ap.ne' rp.ne',Real.log_div vp.ne' (by positivity),
      Real.log_mul (by norm_num) cp.ne',show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    push_cast;linarith only [Real.log_nonneg v1,Real.log_le_log rp rc,lc,zz,Real.log_two_lt_d9]
  have DD: -Real.log D≤7+z:=by
    dsimp only [D];rw [one_div,Real.log_inv,neg_neg,Real.log_mul (by norm_num) cp.ne',show (64:ℝ)=2^6 by norm_num,Real.log_pow];push_cast
    linarith only [Real.log_two_lt_d9,lc,zz]
  have tp:0<(t:ℝ)+4:=by positivity
  have tl:Real.log ((t:ℝ)+4)≤c*z+2:=thermalCount h
  have scaleEq:f*δ=32*n^2*ε*((t:ℝ)+4)^2*S:=by dsimp only [δ];field_simp
  have delta:0<δ:=by dsimp only [δ];positivity
  have logδ:Real.log δ=5*Real.log 2+Real.log (n^2*ε)+2*Real.log ((t:ℝ)+4)+Real.log S-Real.log f:=by
    dsimp only [δ]
    rw [show 32*n^2*ε*((t:ℝ)+4)^2*S=32*(n^2*ε)*((t:ℝ)+4)^2*S by ring]
    rw [Real.log_div (by positivity) fp.ne',Real.log_mul (by positivity) sp.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),show (32:ℝ)=2^5 by norm_num,Real.log_pow,Real.log_pow];push_cast;rfl
  have firelog:-(3*c*z)≤(d:ℝ)*Real.log f:=by
    nlinarith only [mul_le_mul_of_nonneg_left fd (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_right dc zp.le]
  have zc:z≤c*z:=by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤c by linarith) zp.le]
  refine ⟨delta,s1,?_,scaleEq,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (mul_pos (mul_pos (Real.exp_pos _) (pow_pos fp _)) dp)).mp
    rw [Real.log_mul (by norm_num) delta.ne',Real.log_mul (by positivity) dp.ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos fp _).ne',Real.log_exp,Real.log_pow,
      show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [bt,firelog,DD,logδ,nt,small,tl,ls,fd,Real.log_two_lt_d9,zz,zc]
  · apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [Real.log_one,Real.log_mul (by positivity) cp.ne',Real.log_mul (by positivity) tp.ne',nt]
    linarith only [small,tl,lc,csz,zq,Real.log_two_gt_d9,zz,zc]
  · have lg:=Real.log_le_log (show 0<(t:ℝ)+1 by positivity) (show (t:ℝ)+1≤(t:ℝ)+4 by linarith)
    change 20*z≤n at many
    nlinarith only [lg,tl,mul_le_mul_of_nonneg_right many cp.le,mul_le_mul_of_nonneg_left zz cp.le,cm]
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs SeparableLogisticExecution

lemma covers {n L c:ℝ} (h:ThermalInputs L c) (np:0<n) (big:2*c*Real.log L<Real.log n) :
    horizon L c≤⌊n*c/2^143⌋₊ := by
  let t:=horizon L c
  let z:=Real.log L
  obtain ⟨zz,_,_,_,_,_,_,_,_,_,_,_⟩:=thermalGeometry h
  have cp:1≤c:=by linarith only [h.margin]
  have cpos:=zero_lt_one.trans_le cp
  have zl:1024≤z:=zz
  have gap:512≤c*z:=by nlinarith only [mul_le_mul_of_nonneg_left zl cpos.le,cp]
  have hi:Real.log ((t:ℝ)+4)≤c*z+2:=thermalCount h
  apply Nat.le_floor
  apply le_trans (show (t:ℝ)≤t+4 by linarith)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul np.ne' cpos.ne',Real.log_pow]
  push_cast
  linarith only [hi,gap,big,Real.log_nonneg cp,Real.log_two_lt_d9]

lemma hardOfRoom {p:Params} (P:Instance p) (rp:0<p.R) (yp:0<p.γ) (ep:0<p.ε) (zero:p.ε<Real.log 2)
    {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (h:ThermalInputs L ((p.R/p.γ)^2))
    (nBig:10*(p.R/p.γ)^2≤(p.n:ℝ)) (many:20*Real.log L≤(p.n:ℝ)) {η:ℝ} (step:0<η) (T:ℕ)
    (bound:T≤max ⌊(p.n:ℝ)*(p.R/p.γ)^2/2^143⌋₊ (horizon L ((p.R/p.γ)^2))) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let z:=Real.log L
  let d:=degree L c
  let r:=d+2
  let v:=slack L c
  let K:=⌈Real.log (16*c/v)⌉₊
  let b:=clock L c
  let t:=horizon L c
  let N:=(p.n:ℕ)-r
  have lp:=h.positive
  obtain ⟨zz,_,v1,vc,d2,dl,_,_,_,_,_,_⟩:=thermalGeometry h
  change 1024≤z at zz
  change 1≤v at v1
  change v≤c/4 at vc
  change 2≤d at d2
  change (d:ℝ)+4+v≤c at dl
  have cm:128≤c:=h.margin
  have re:(r:ℝ)=(d:ℝ)+2:=by dsimp only [r];push_cast;rfl
  have rc:(r:ℝ)+2+v≤c:=by linarith only [dl,re]
  have nn:1280≤n:=by linarith only [cm,nBig]
  have np:0<n:=by linarith
  have cp:0<c:=by linarith
  have gp:0<g:=div_pos yp rp
  have gg:g^2=1/c:=by dsimp only [g,c];field_simp
  have ne:n*p.ε≤1:=by
    have gl:=Real.exp_le_exp.mpr lp.le
    rw [ell,Real.exp_zero,Real.exp_log (one_div_pos.mpr (show 0<2*n*p.ε by positivity)),le_div_iff₀ (show 0<2*n*p.ε by positivity)] at gl
    nlinarith only [gl]
  have sample (bnd:T≤⌊n*c/2^143⌋₊) : ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
    obtain ⟨I,hh⟩:=SeparableLogisticIsotonic.RowCapacity.sample P ep zero rp yp step (T:=T) (by linarith) (by linarith) ne
      (by have b0:0≤n*c/2^143:=by positivity
          nlinarith only [(Nat.cast_le (α:=ℝ).mpr bnd).trans (Nat.floor_le b0)])
    exact ⟨I,hh T le_rfl⟩
  rcases le_max_iff.mp bound with left|more
  · exact sample left
  by_cases active:Real.log n≤2*c*z
  swap
  · exact sample (more.trans (covers h np (lt_of_not_ge active)))
  have r2:3≤r:=by dsimp only [r];omega
  have rn:(r:ℝ)≤n:=by linarith only [rc,v1,nBig,cm]
  have rN:r≤(p.n:ℕ):=by dsimp only [n] at rn;exact_mod_cast rn
  have Ne:(N:ℝ)=n-(r:ℝ):=by dsimp only [n,N];rw [Nat.cast_sub rN]
  have n9:9*n≤10*(N:ℝ):=by rw [Ne];linarith only [nBig,rc,v1]
  have N2:2≤(N:ℝ):=by linarith only [nn,n9]
  have nRs: 64*(r:ℝ)≤(N:ℝ)^2:=by
    have h:(r:ℝ)≤N:=by linarith only [Ne,nBig,rc,v1,cm]
    have hh:64≤(N:ℝ):=by linarith only [nn,n9]
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N),h]
  have denom:0<(N:ℝ)^2-r:=by nlinarith only [nRs,r2,show (3:ℝ)≤r by exact_mod_cast r2]
  have cap:n^2/((N:ℝ)^2-r)≤2:=by
    rw [div_le_iff₀ denom];nlinarith only [nRs,mul_self_le_mul_self (show 0≤9*n by positivity) n9]
  have geo:g^2*((r:ℝ)+((N:ℝ)+r)^2/((N:ℝ)^2-r)+v)≤1:=by
    rw [show (N:ℝ)+r=n by linarith only [Ne],gg,one_div,inv_mul_eq_div,div_le_one cp]
    linarith only [cap,rc]
  let a:=v/(16*c)
  let f:=a/r
  let S:=-Real.log p.ε
  let δ:=32*n^2*p.ε*((t:ℝ)+4)^2*S/f
  have vp:=zero_lt_one.trans_le v1
  have ae:v*g^2/16=a:=by dsimp only [a];rw [gg];ring
  have dEq:min v 1*g^2/64=1/(64*c):=by rw [gg,min_eq_right v1];ring
  have rdeg:r-2=d:=by dsimp only [r];omega
  have ae0:0<a:=div_pos vp (by positivity)
  have edge:Real.exp (-(K:ℝ))≤a:=by
    apply (Real.log_le_log_iff (Real.exp_pos _) ae0).mp
    rw [Real.log_exp]
    have kr:Real.log (16*c/v)≤K:=Nat.le_ceil _
    dsimp only [a]
    rw [Real.log_div vp.ne' (by positivity)]
    rw [Real.log_div (by positivity) vp.ne'] at kr
    linarith only [kr]
  obtain ⟨dp,s1,fire,scale,tiny,risk⟩:=thermal h nBig many ep ell active
  rw [←re] at dp fire scale
  have chron:(K+12)^d*t≤(b+d).choose d:=by rw [mul_comm];exact Nat.div_mul_le_self ..
  obtain ⟨I,miss⟩:=LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFirings.hard
    (p:=p) (r:=r) (m:=N) (by dsimp only [N];omega) r2 gp vp geo N2
    (by nlinarith only [nRs,Nat.cast_nonneg (α:=ℝ) r]) (by dsimp only [g];field_simp) rp ep zero
    (by rfl : -Real.log p.ε=S) s1 (by rfl : c=(p.R/p.γ)^2) cm
    (by nlinarith only [mul_le_mul nn cm (by norm_num : (0:ℝ)≤128) np.le]) (δ:=δ) dp b K t (by rw [ae];exact edge)
    (by rw [rdeg];exact chron) (by rw [rdeg,ae,dEq];exact fire) (by rw [ae];exact scale) tiny risk η step
  exact ⟨I,miss T more⟩

lemma hard {p:Params} (P:Instance p) (rp:0<p.R) (yp:0<p.γ) (ep:0<p.ε) (zero:p.ε<Real.log 2)
    {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (h:Inputs L ((p.R/p.γ)^2))
    (nBig:10*(p.R/p.γ)^2≤(p.n:ℝ)) (many:20*Real.log L≤(p.n:ℝ)) {η:ℝ} (step:0<η) (T:ℕ)
    (bound:T≤max ⌊(p.n:ℝ)*(p.R/p.γ)^2/2^143⌋₊ (horizon L ((p.R/p.γ)^2))) :
    ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := hardOfRoom P rp yp ep zero ell h.toThermal nBig many step T bound

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
