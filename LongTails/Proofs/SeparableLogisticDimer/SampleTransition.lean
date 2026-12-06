import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.UniformComparison
import LongTails.Proofs.SeparableLogisticIsotonic.CutBudgetComparison

namespace LongTails.Proofs.SeparableLogisticDimer.SampleTransition
open LongTails.Proofs.SeparableLogisticIsotonic
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticContactStep

lemma simple {R:ℝ} (hi:2≤R) :
    let u:=3/(R-1)
    (2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1 ∧
    ∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1 := by
  intro u
  have rp:0<R:=by linarith
  have pos:0<R-1:=by linarith
  have up:0≤u:=by dsimp [u];positivity
  have ur:u*(R-1)=3:=div_mul_cancel₀ _ pos.ne'
  have pow₁:(2/3:ℝ)^u≤(R-1)/R:=by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have l:=Real.log_le_sub_one_of_pos (by norm_num : 0<(2/3:ℝ))
    have z:=Real.add_one_le_exp (-(Real.log (2/3)*u))
    have lg:1+u/3≤Real.exp (-(Real.log (2/3)*u)):=by nlinarith only [z,mul_le_mul_of_nonneg_right l up]
    rw [Real.exp_neg,←one_div] at lg
    rw [le_div_iff₀ (Real.exp_pos _)] at lg
    rw [le_div_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_right lg pos.le,
      congrArg (fun a:ℝ=>a*Real.exp (Real.log (2/3)*u)) ur]
  have other {a:ℝ} (one:1≤a):R^(-a)≤1/R:=by
    rw [one_div,←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have total:(R-1)/R+1/R=1:=by field_simp;ring
  constructor
  · have ys:(1/3:ℝ)^u≤1:=Real.rpow_le_one (by norm_num) (by norm_num) up
    have t:=mul_le_mul ys (other (a:=5/4) (by norm_num)) (Real.rpow_nonneg rp.le _) zero_le_one
    linarith only [pow₁,t,total]
  · intro x xp xs
    have a:=Real.rpow_le_rpow xp.le (show x≤2/3 by linarith) up
    have b:=other (a:=1+2*x*(1-x)) (by nlinarith only [mul_nonneg xp.le (show 0≤1-x by linarith)])
    linarith only [a,b,pow₁,total]

lemma envelope {p:Params} (ep:0<p.ε) (cm:1≤(p.R/p.γ)^2) :
    let c:=(p.R/p.γ)^2
    let n:=(p.n:ℝ)
    let L:=Real.log (131072*(max n (2*c/p.ε))*c)
    let R:=max 2 (1+L/c)
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^38*(1+n*c+(Real.exp 3*R)^c) := by
  intro c n L R
  let u:=3/(R-1)
  let A:=131072*(max n (2*c/p.ε))*c
  have cp:0<c:=zero_lt_one.trans_le cm
  have n1:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have ap:0<A:=mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (n1.trans (le_max_left ..)))) cp
  have r2:2≤R:=le_max_left ..
  have pos:0<R-1:=by linarith
  have rp:0<R:=by linarith
  have up:0≤u:=by dsimp [u];positivity
  have ur:u*(R-1)=3:=div_mul_cancel₀ _ pos.ne'
  have rq:1+L/c≤R:=le_max_right ..
  have q:L≤(R-1)*c:=by simpa only [sub_mul,one_mul] using ((div_le_iff₀ cp).mp (show L/c≤R-1 by linarith only [rq]))
  have tax:u*L≤3*c:=by nlinarith only [mul_le_mul_of_nonneg_left q up,congrArg (fun a:ℝ=>a*c) ur]
  have term:A^u*R^c≤(Real.exp 3*R)^c:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos ap _).ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_rpow ap,Real.log_rpow rp,
      Real.log_rpow (mul_pos (Real.exp_pos _) rp),Real.log_mul (Real.exp_pos _).ne' rp.ne',Real.log_exp]
    change u*L+c*Real.log R≤_
    linarith only [tax]
  obtain ⟨flat,mark⟩:=simple r2
  have cost:=MarkerPrice.duration n1 cm ep r2 up flat mark
  change c/(scale n c p.ε*p.ε)≤5*A^u*R^c at cost
  have sp:0<scale n c p.ε:=by unfold scale;positivity
  have ub:SeparableLogisticLossGD.budget p (0:Fin 1)≤LongTails.Algorithms.SeparableLogisticContactStep.count p:=by
    unfold SeparableLogisticLossGD.budget;rw [show (2:ℝ)^35=34359738368 by norm_num];exact (min_le_right ..).trans (min_le_left ..)
  have round:=Nat.ceil_lt_add_one (show 0≤34359738368*(1+n*c+c/(scale n c p.ε*p.ε)) by positivity)
  change (LongTails.Algorithms.SeparableLogisticContactStep.count p:ℝ)<_ at round
  nlinarith only [round,Nat.cast_le (α:=ℝ).mpr ub,cost,term,mul_nonneg (zero_le_one.trans n1) cp.le,Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 3) rp) c]

end LongTails.Proofs.SeparableLogisticDimer.SampleTransition
