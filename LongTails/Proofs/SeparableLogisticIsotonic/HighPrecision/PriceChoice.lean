import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Execution

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice

noncomputable def exponent (R δ:ℝ):ℝ :=
  max (Real.log (1+R^(-(1+δ)))/Real.log 2)
    (-Real.log (1-R^(-(1-4*δ^2)))/(-Real.log δ))

lemma tune {R δ:ℝ} (high:1<R) (pos:0<δ) (small:δ≤1/4) :
    let u:=exponent R δ
    0≤u ∧ (1/2:ℝ)^u*(1+R^(-(1+δ)))≤1 ∧ δ^u+R^(-(1-4*δ^2))≤1 := by
  intro u
  have rp:=zero_lt_one.trans high
  let a:=R^(-(1+δ))
  let b:=R^(-(1-4*δ^2))
  have ap:0<a:=Real.rpow_pos_of_pos rp _
  have bp:0<b:=Real.rpow_pos_of_pos rp _
  have de:1-4*δ^2>0:=by nlinarith only [mul_self_le_mul_self pos.le small]
  have b1:b<1:=by dsimp only [b];exact Real.rpow_lt_one_of_one_lt_of_neg high (neg_neg_of_pos de)
  have dl:Real.log δ<0:=Real.log_neg pos (by linarith)
  have tw:0<Real.log 2:=Real.log_pos (by norm_num)
  have al:0≤Real.log (1+a):=Real.log_nonneg (by linarith)
  have l1:Real.log (1+a)/Real.log 2≤u:=le_max_left ..
  have l2:(-Real.log (1-b))/(-Real.log δ)≤u:=le_max_right ..
  have x:Real.log (1+a)≤u*Real.log 2:=(div_le_iff₀ tw).mp l1
  have y:-Real.log (1-b)≤u*(-Real.log δ):=(div_le_iff₀ (neg_pos.mpr dl)).mp l2
  refine ⟨(div_nonneg al tw.le).trans l1,?_,?_⟩
  · change (1/2:ℝ)^u*(1+a)≤1
    apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)) zero_lt_one).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : 0<(1/2:ℝ)) _).ne' (by linarith : 1+a≠0),
      Real.log_rpow (by norm_num),one_div,Real.log_inv,Real.log_one]
    linarith only [x]
  · change δ^u+b≤1
    have z:δ^u≤1-b:=by
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos pos _) (by linarith)).mp
      rw [Real.log_rpow pos];linarith only [y]
    linarith only [z]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice

lemma sectorTune {q R:ℝ} (qp:0<q) (large:16≤R) (room:16≤Real.log R)
    (qsize:q≤2*Real.log R) (price:q*Real.log 2≤Real.log (2*Real.log R)) :
    let t:=Real.sqrt (Real.log R)
    let δ:=1/(2*t)
    0<δ ∧ δ≤1/4 ∧ exponent R δ≤128/(R*q) := by
  intro t δ
  have rp:0<R:=by linarith
  have lp:0<Real.log R:=by linarith
  have tp:0<t:=Real.sqrt_pos.mpr lp
  have ts:t^2=Real.log R:=Real.sq_sqrt lp.le
  have t4:4≤t:=by nlinarith only [room,ts,tp]
  have dp:0<δ:=by dsimp only [δ];positivity
  have ds:δ≤1/4:=by dsimp only [δ];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have lelog:1/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have ltw:0<Real.log 2:=by linarith
  have dlog:-Real.log δ=Real.log 2+Real.log t:=by dsimp only [δ];rw [one_div,Real.log_inv,neg_neg,Real.log_mul (by norm_num) tp.ne']
  have dl:q/8≤ -Real.log δ:=by
    rw [dlog];rw [←ts,Real.log_mul (by norm_num) (sq_pos_of_pos tp).ne',Real.log_pow] at price
    push_cast at price
    nlinarith only [price,ltw,mul_le_mul_of_nonneg_left lelog qp.le,Real.log_nonneg (show 1≤t by linarith)]
  have dlpos:0< -Real.log δ:=by linarith
  let a:=R^(-(1+δ))
  let b:=R^(-(1-4*δ^2))
  have ap:0<a:=Real.rpow_pos_of_pos rp _
  have bp:0<b:=Real.rpow_pos_of_pos rp _
  have id:δ*(2*t)=1:=div_mul_cancel₀ _ (by positivity)
  have aid : a=1/(R*Real.exp (t/2)):=by
    dsimp only [a]
    rw [Real.rpow_neg rp.le,←one_div,Real.rpow_add rp,Real.rpow_one,Real.rpow_def_of_pos rp]
    congr 3
    nlinarith only [ts,congrArg (fun x:ℝ=>t*x) id,congrArg (fun x:ℝ=>δ*x) ts]
  have bid : b=Real.exp 1/R:=by
    dsimp only [b]
    rw [show -(1-4*δ^2)=4*δ^2+(-1) by ring,Real.rpow_add rp,Real.rpow_neg_one,←div_eq_mul_inv,
      Real.rpow_def_of_pos rp]
    congr 2
    nlinarith only [congrArg (fun x:ℝ=>x^2) id,congrArg (fun x:ℝ=>δ^2*x) ts]
  have exp1:Real.exp 1≤3:=by linarith only [Real.exp_one_lt_d9]
  have b3:b*R≤3:=by rwa [bid,div_mul_cancel₀ _ rp.ne']
  have bhalf:b≤1/2:=by nlinarith only [b3,mul_le_mul_of_nonneg_right large bp.le]
  have z:0<1-b:=by linarith
  have logB:-Real.log (1-b)≤2*b:=by
    have inv:=Real.log_le_sub_one_of_pos (inv_pos.mpr z)
    rw [Real.log_inv] at inv
    apply inv.trans
    apply (sub_le_iff_le_add).mpr
    rw [←one_div,div_le_iff₀ z]
    nlinarith only [mul_le_mul_of_nonneg_right bhalf bp.le]
  have e4:=Real.add_one_le_exp (t/4)
  have mul:=mul_self_le_mul_self (by linarith only [tp] : 0≤t/4+1) e4
  rw [←Real.exp_add,show t/4+t/4=t/2 by ring] at mul
  have qe:q≤32*Real.exp (t/2):=by nlinarith only [qsize,ts,mul,tp]
  have aq:a*(R*q)≤32:=by
    rw [aid,one_div,inv_mul_eq_div,div_le_iff₀ (mul_pos rp (Real.exp_pos _))]
    nlinarith only [mul_le_mul_of_nonneg_left qe rp.le]
  refine ⟨dp,ds,max_le ?_ ?_⟩
  · rw [div_le_iff₀ ltw]
    change Real.log (1+a)≤128/(R*q)*Real.log 2
    have logA:=Real.log_le_sub_one_of_pos (show 0<1+a by linarith)
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos rp qp)]
    nlinarith only [mul_le_mul_of_nonneg_right logA (mul_nonneg rp.le qp.le),aq,lelog]
  · rw [div_le_iff₀ dlpos]
    change -Real.log (1-b)≤128/(R*q)*(-Real.log δ)
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos rp qp)]
    nlinarith only [mul_le_mul_of_nonneg_right logB (mul_nonneg rp.le qp.le),
      mul_le_mul_of_nonneg_right b3 qp.le,dl,qp]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice
