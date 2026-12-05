import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeDuration
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeResources
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPhysical
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource CalendarSource.PriceTree CalendarTrace CalendarPrice CutTree
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
attribute [local instance] Realization.ft Realization.di Realization.ng Realization.ip Realization.fd

def lossFactor (Z C:ℝ) (d:ℕ):ℝ:=2^(3*roundsUsed Z C d+2^d+20)*Z^(200*10^d+8*(2^d-1):ℕ)

lemma executeWith {p:Params} {z Z C P D:ℝ} {d:ℕ} (X:Window (p.n:ℝ) C p.ε z Z d)
    (src:C≤P) (topP:P≤2*z^4) (D8:8192≤D)
    (run:let h:=scale (Real.exp Z) C p.ε
         let V:=width (Z^8) (pitch h Z d) 0
         ∃B:Realization V (V^(2^d:ℕ)) ((Z^32)^(10^d:ℕ)) (1-4/Z^7+d/(Z^8)),
           2*W (131072*h) C≤(D*C)*B.trace.length ∧ 16+‖B.trace.axis‖^2≤P)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (paid:T≤⌊1/(D*scale (p.n:ℝ) C p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let h:=scale (Real.exp Z) C p.ε
  let g:=scale (p.n:ℝ) C p.ε
  let F:=D*C
  obtain ⟨low,lg,zz,_,sl,cmin,_,virt⟩:=basic X
  obtain ⟨mg,ratio,_,acc,_,nc,hh⟩:=compareFor X topP
  change h≤2*g at ratio
  have Z1:1≤Z:=by linarith only [low]
  have Zp:=zero_lt_one.trans_le Z1
  have c1:1≤C:=by linarith only [low,cmin]
  have cp:=zero_lt_one.trans_le c1
  have ep:=X.acc
  have nz:=X.pop
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have nh:1≤h:=by linarith only [hh]
  have gp:0<g:=(Real.exp_pos Z).trans_le mg
  have Dp:0<D:=by linarith only [D8]
  have Fp:0<F:=mul_pos Dp cp
  have F8:8192≤F:=D8.trans (le_mul_of_one_le_right Dp.le c1)
  have np:0<(F*g*p.ε):=mul_pos (mul_pos Fp gp) ep
  have den:0<D*g*p.ε:=mul_pos (mul_pos Dp gp) ep
  have paid':(T:ℝ)*(D*g*p.ε)≤1:=(le_div_iff₀ den).mp (((Nat.cast_le (α:=ℝ)).mpr paid).trans (Nat.floor_le (one_div_nonneg.mpr den.le)))
  have hit:(T:ℝ)*(F*g*p.ε)≤C:=by dsimp only [F];nlinarith only [mul_le_mul_of_nonneg_right paid' cp.le]
  by_cases small:η*p.R^2≤h
  · have cost:(T:ℝ)*(h*p.ε)*4096≤C:=by
      have b:4096*h≤F*g:=by nlinarith only [ratio,mul_le_mul_of_nonneg_right F8 gp.le]
      nlinarith only [mul_le_mul_of_nonneg_right b (mul_nonneg (Nat.cast_nonneg T) ep.le),hit]
    have l: p.ε≤1:=he.le.trans (by linarith only [Real.log_two_lt_d9])
    have raw:(T:ℝ)*p.ε≤C:=by
      have a:=mul_le_mul_of_nonneg_right nh (mul_nonneg (Nat.cast_nonneg T) ep.le)
      nlinarith only [cost,a,mul_nonneg (Nat.cast_nonneg T) ep.le]
    have up:(T:ℝ)+1≤2*C/p.ε:=by rw [le_div_iff₀ ep];nlinarith only [raw,l,c1]
    have log:=Real.log_le_log (show 0<(T:ℝ)+1 by positivity) up
    rw [Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num) cp.ne'] at log
    have nlarge:128≤(p.n:ℝ)-1:=by linarith only [X.large,show z≤(p.n:ℝ)-1 by rw [X.log];exact Real.log_le_sub_one_of_pos nz]
    have logb:16*(6+Real.log ((T:ℝ)+1))≤((p.n:ℝ)-1)*C:=by
      nlinarith only [log,Real.log_le_sub_one_of_pos cp,Real.log_two_lt_d9,X.precision,cmin,low,c1,mul_le_mul_of_nonneg_right nlarge cp.le]
    exact CalendarSmall.fromCosts (by linarith only [cmin,low,src]) ex step rp yp ep he
      (by exact_mod_cast (show (2:ℝ)≤p.n by linarith only [nlarge])) nc acc hh small (cost.trans src) (logb.trans (mul_le_mul_of_nonneg_left src (by linarith only [nlarge])))
  obtain ⟨B,run,price⟩:=run
  have cross:= (Balance.crossing (Real.one_le_exp_iff.mpr Zp.le) c1 ep).2.1
  change C≤h*p.ε*W (131072*h) C at cross
  have time:T≤B.trace.length:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_of_mul_le_mul_right (a:=F*g*p.ε) _ np
    have h0:0≤p.ε*W (131072*h) C:=mul_nonneg ep.le (Nat.cast_nonneg _)
    nlinarith only [hit,cross,mul_le_mul_of_nonneg_right ratio h0,
      mul_le_mul_of_nonneg_right run (mul_pos gp ep).le]
  obtain ⟨fit,fund,heat,tune,ck⟩:=resources X
  let K:=Z^(32*10^d:ℕ)
  let V:=width (Z^8) (pitch h Z d) 0
  have cstage:(d:ℝ)/Z^8≤4/Z^7:=by
    have dZ:(d:ℝ)≤Z:=by linarith only [(exponents d).2.1,sl,zz,X.large]
    rw [div_le_div_iff₀ (pow_pos Zp _) (pow_pos Zp _)]
    nlinarith only [mul_le_mul_of_nonneg_right dZ (pow_nonneg Zp.le 7),pow_nonneg Zp.le 8]
  have norm:Shape B.trace V (V^(2^d:ℕ)) K (1/2) (1-4/Z^7+d/(Z^8)):=by
    change Shape B.trace V (V^(2^d:ℕ)) (Z^(32*10^d:ℕ)) _ _
    rw [pow_mul];exact B.valid
  have shape:Shape B.trace V (V^(2^d:ℕ)) K (1/8) 1:={norm with norm:=fun i=>⟨by linarith only [(norm.norm i).1],by linarith only [(norm.norm i).2,cstage]⟩}
  have gp':0<p.γ/p.R:=div_pos yp rp
  have id:(p.γ/p.R)^2*P=1:=by rw [ex];field_simp
  have v1:1≤V:=one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ Z1) (one_le_pow₀ (scaleFacts X).1))
  have vw:V≤V^(2^d:ℕ):=by simpa only [pow_one] using pow_le_pow_right₀ v1 (Nat.one_le_pow d 2 (by decide))
  have Y:Window (p.n:ℝ) P p.ε z Z d:={X with floor:=X.floor.trans src,top:=topP}
  have actual:=CalendarInteger.hard B.trace shape (one_le_pow₀ Z1) v1 vw tune price (resources Y).2.2.2.2 rp gp'
    (show p.R*(p.γ/p.R)=p.γ by field_simp) id he fit fund heat
    ((le_mul_of_one_le_right (mul_pos (zero_lt_one.trans_le nh) ep).le n1).trans acc) (le_of_not_ge small)
  obtain ⟨I,fail⟩:=actual
  exact ⟨I,fun j bound=>fail j (bound.trans time)⟩

lemma budgetHard {p:Params} {z Z C:ℝ} {d:ℕ} (X:Window (p.n:ℝ) C p.ε z Z d)
    (ex:C=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (paid:T≤⌊1/(lossFactor Z C d*scale (p.n:ℝ) C p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let D:=lossFactor Z C d
  have low:10000000000≤Z:=(basic X).1
  have Z1:1≤Z:=by linarith only [low]
  have D8:8192≤D:=by
    have bin:2^(13:ℕ)≤(2:ℝ)^(3*roundsUsed Z C d+2^d+20:ℕ):=pow_le_pow_right₀ (by norm_num) ((by decide:13≤20).trans (Nat.le_add_left 20 _))
    dsimp only [D,lossFactor]
    exact (by norm_num:(8192:ℝ)≤2^(13:ℕ)).trans (bin.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ Z1)))
  apply executeWith X le_rfl X.top D8 _ ex he rp yp step paid
  obtain ⟨B,run,price⟩:=duration X
  refine ⟨B,?_,price⟩
  convert run using 1;dsimp only [D,lossFactor];ring

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
