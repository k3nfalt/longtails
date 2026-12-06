import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerEstimate
import LongTails.Theorems.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticContactStep

lemma saddle {M:ℝ} (mp:0<M) (high:128≤Real.log M) :
    let w:=Real.log M
    let q:=Real.log w
    let J:=q+Real.log q+1
    let R:=1+M/J
    ∃u:ℝ, 2≤R ∧ 0≤u ∧ u*M≤1 ∧ (2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1 ∧
      ∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1 := by
  intro w q J R
  have wp:0<w:=by dsimp only [w];linarith only [high]
  have q1:1≤q:=by rw [show q=Real.log w from rfl,Real.le_log_iff_exp_le wp];linarith only [Real.exp_one_lt_d9,high]
  have qp:0<q:=zero_lt_one.trans_le q1
  have jlo:q≤J:=by dsimp only [J];linarith only [Real.log_nonneg q1]
  have jp:=qp.trans_le jlo
  have jhi:J≤2*q:=by dsimp only [J];linarith only [Real.log_le_sub_one_of_pos qp]
  have wq:=Real.log_le_sub_one_of_pos (show 0<w/16 by positivity)
  rw [Real.log_div wp.ne' (by norm_num),show Real.log 16=4*Real.log 2 by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow];norm_num] at wq
  change q-4*Real.log 2≤w/16-1 at wq
  have lj:Real.log J≤w/3:=by linarith only [Real.log_le_sub_one_of_pos jp,jhi,wq,high,Real.log_two_lt_d9]
  have pp:0<M/J:=div_pos mp jp
  have rp:0<R:=by dsimp only [R];positivity
  have lg:=Real.log_le_log pp (show M/J≤R by dsimp [R];linarith)
  rw [Real.log_div mp.ne' jp.ne'] at lg
  change w-Real.log J≤Real.log R at lg
  let a:=(3/2:ℝ)*Real.log R
  have ar:w≤a:=by dsimp [a];linarith only [lg,lj]
  have loga:q≤Real.log a:=Real.log_le_log wp ar
  let D:=Real.log a+Real.log (Real.log a)+1
  have jd:J≤D:=by dsimp only [D,J];linarith only [loga,Real.log_le_log qp loga]
  have u:=MarkerPrice.logPrice rp (by linarith only [lg,lj,high] : 64≤Real.log R)
  let t:=1/((R-1)*D)
  obtain ⟨r2,u0,flat,mark⟩:=u
  refine ⟨t,r2,u0,?_,flat,mark⟩
  have z:R-1=M/J:=by dsimp [R];ring
  have dp:=jp.trans_le jd
  have tp:0<(R-1)*D:=mul_pos (by linarith only [r2]) dp
  have paid:t*((R-1)*D)=1:=div_mul_cancel₀ _ tp.ne'
  have g:=mul_le_mul_of_nonneg_left jd (show 0≤M/J by positivity)
  rw [div_mul_cancel₀ _ jp.ne'] at g
  rw [z] at paid
  have tn:0≤t:=u0
  exact (mul_le_mul_of_nonneg_left g tn).trans paid.le

lemma pricedAt {p:Params} {C:ℝ} (ep:0<p.ε) (cm:1≤(p.R/p.γ)^2) (cap:(p.R/p.γ)^2≤C) :
    let c:=(p.R/p.γ)^2
    let n:=(p.n:ℝ)
    let A:=131072*(max n (2*C/p.ε))*C
    let M:=Real.log A/C
    let q:=Real.log (Real.log M)
    let J:=q+Real.log q+1
    128≤Real.log M →
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^35*(1+n*c+5*(Real.exp 1*(1+M/J))^C)+1 := by
  intro c n A M q J high
  have cp:=zero_lt_one.trans_le cm
  have cmC:=cm.trans cap
  have cpC:=cp.trans_le cap
  have n1:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have minA:2≤A:=by dsimp only [A];nlinarith only [mul_le_mul (n1.trans (le_max_left n (2*C/p.ε))) cmC zero_le_one (zero_le_one.trans (n1.trans (le_max_left n (2*C/p.ε))))]
  have ap:0<A:=by linarith
  have mp:0<M:=div_pos (Real.log_pos (by linarith)) cpC
  let R:=1+M/J
  obtain ⟨u,r2,up,fit,flat,mark⟩:=saddle mp high
  have rp:0<R:=by change 2≤R at r2;linarith
  have cost:=MarkerPrice.duration n1 cm ep r2 up flat mark
  let A₀:=131072*(max n (2*c/p.ε))*c
  change c/(scale n c p.ε*p.ε)≤5*A₀^u*R^c at cost
  have lifted:A₀≤A:=by dsimp only [A₀,A];gcongr
  have a0:0<A₀:=mul_pos (mul_pos (by norm_num) ((zero_lt_one.trans_le n1).trans_le (le_max_left ..))) cp
  have parent:A₀^u*R^c≤A^u*R^C:=mul_le_mul (Real.rpow_le_rpow a0.le lifted up)
    (Real.rpow_le_rpow_of_exponent_le (by change 2≤R at r2;linarith) cap)
    (Real.rpow_nonneg rp.le _) (Real.rpow_nonneg ap.le _)

  have aid:M*C=Real.log A:=div_mul_cancel₀ _ cpC.ne'
  have pay:u*Real.log A≤C:=by nlinarith only [mul_le_mul_of_nonneg_right fit cpC.le,congrArg (fun x:ℝ=>u*x) aid]
  have together:A^u*R^C≤(Real.exp 1*R)^C:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos ap _).ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_rpow ap,Real.log_rpow rp,
      Real.log_rpow (mul_pos (Real.exp_pos _) rp),Real.log_mul (Real.exp_pos _).ne' rp.ne',Real.log_exp]
    linarith only [pay]
  have sp:0<scale n c p.ε:=by unfold scale;positivity
  have ub:SeparableLogisticLossGD.budget p (0:Fin 1)≤LongTails.Algorithms.SeparableLogisticContactStep.count p:=by
    unfold SeparableLogisticLossGD.budget;rw [show (2:ℝ)^35=34359738368 by norm_num];exact (min_le_right ..).trans (min_le_left ..)
  have round:=Nat.ceil_lt_add_one (show 0≤34359738368*(1+n*c+c/(scale n c p.ε*p.ε)) by positivity)
  change (LongTails.Algorithms.SeparableLogisticContactStep.count p:ℝ)<_ at round
  change _≤2^35*(1+n*c+5*(Real.exp 1*R)^C)+1
  nlinarith only [round,Nat.cast_le (α:=ℝ).mpr ub,cost,parent,together]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.SampleTransition
