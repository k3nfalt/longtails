import LongTails.Proofs.SeparableLogisticRepeatedRank.Bounds
open Real
namespace LongTails.Proofs.SeparableLogisticRepeatedRank
lemma strongScale {c S:ℝ}(cm:64≤c)(deep:(2^18*log c)^c≤S):
    (2^18*log c)*c≤S:=by
  let h:=2^18*log c
  have cp:0<c:=by linarith only [cm]
  have lc:1≤log c:=by apply (le_log_iff_exp_le cp).mpr;linarith only [exp_one_lt_d9,cm]
  have lp:0<log c:=zero_lt_one.trans_le lc
  have hp:0<h:=by dsimp only [h];positivity
  have h3:3≤h:=by dsimp only [h];norm_num;linarith only [lc]
  have lh:1≤log h:=by apply (le_log_iff_exp_le hp).mpr; linarith only [h3,exp_one_lt_d9]
  have x:c≤h^(c-1):=by
    rw [rpow_def_of_pos hp]
    nlinarith only [add_one_le_exp (log h*(c-1)), mul_nonneg (sub_nonneg.mpr lh) (show 0≤c-1 by linarith only [cm])]
  have hc:h*c≤S:=by
    have t:=mul_le_mul_of_nonneg_left x hp.le
    rw [show h*h^(c-1)=h^c by rw [mul_comm h,←Real.rpow_add_one hp.ne',show c-1+1=c by ring] ] at t
    exact t.trans deep
  exact hc

lemma packingRatio {c S L D:ℝ}(cm:64≤c)(ds:0≤D)
    (deep:(2^18*log c)^c≤S)
    (cost:L=(12*S-log 2)/100-(10*log 2+2*log c))
    (lower:((⌊L/(4*c*log c)⌋₊-1:ℕ)^(⌊c⌋₊-5):ℝ)≤D):
    c≤S ∧ (1024*S/c)^c ≤ D*S^7:=by
  let h:=2^18*log c
  let y:=S/(256*c*log c)
  let m:=⌊L/(4*c*log c)⌋₊-1
  let d:=⌊c⌋₊-5
  have cp:0<c:=by linarith only [cm]
  have lc:1≤log c:=by apply (le_log_iff_exp_le cp).mpr;linarith only [exp_one_lt_d9,cm]
  have lp:0<log c:=zero_lt_one.trans_le lc
  have hp:0<h:=by dsimp only [h];positivity
  have h3:3≤h:=by dsimp only [h];norm_num;linarith only [lc]
  have hc:h*c≤S:=strongScale cm deep
  have cs:c≤S:=(le_mul_of_one_le_left cp.le (by linarith only [h3]:1≤h)).trans hc
  have sp:=cp.trans_le cs
  have big:262144*c*log c≤S:=by dsimp only [h] at hc;norm_num at hc;nlinarith only [hc]
  have cl:c*log c≥c:=le_mul_of_one_le_right cp.le lc
  have lsc:log c≤c:= (log_le_sub_one_of_pos cp).trans (by linarith)
  have y1:1≤y:=by
    dsimp only [y];apply (one_le_div (by positivity)).mpr
    nlinarith only [big,cl,cp.le]
  have den:0<4*c*log c:=by positivity
  have Ls:S/16≤L:=by nlinarith only [cost,big,cl,lc,cm,lsc,log_two_lt_d9,cs]
  have four:4*y≤L/(4*c*log c):=by
    dsimp only [y]
    rw [show 4*(S/(256*c*log c))=(S/16)/(4*c*log c) by ring]
    exact div_le_div_of_nonneg_right Ls den.le
  have ym:y≤(m:ℝ):=by
    have cash:=Nat.lt_floor_add_one (L/(4*c*log c))
    have nat:⌊L/(4*c*log c)⌋₊≤m+1:=by dsimp only [m];omega
    have cast:(⌊L/(4*c*log c)⌋₊:ℝ)≤(m:ℝ)+1:=by exact_mod_cast nat
    linarith only [cash,cast,four,y1]
  have ys:y≤S:=div_le_self sp.le (by nlinarith only [cl,cm])
  have du:c≤(d:ℝ)+6:=by
    have f:5≤⌊c⌋₊:=Nat.le_floor (by exact_mod_cast (show 5≤c by linarith only [cm]))
    dsimp only [d];rw [Nat.cast_sub f];norm_num
    linarith only [Nat.lt_floor_add_one c]
  have gd:y^d≤D:=by
    change (m:ℝ)^d≤D at lower
    exact (pow_le_pow_left₀ (zero_le_one.trans y1) ym d).trans lower
  have bill:y^c≤D*S^6:=by
    have r:=rpow_le_rpow_of_exponent_le y1 du
    rw [Real.rpow_add (zero_lt_one.trans_le y1),rpow_natCast,show y^(6:ℝ)=y^6 by norm_cast] at r
    exact r.trans (mul_le_mul gd (pow_le_pow_left₀ (zero_le_one.trans y1) ys 6) (pow_nonneg (zero_le_one.trans y1) _) ds)
  have eq:1024*S/c=h*y:=by dsimp only [h,y];field_simp;ring
  rw [eq,Real.mul_rpow hp.le (zero_le_one.trans y1)]
  have paid:=mul_le_mul deep bill (rpow_nonneg (zero_le_one.trans y1) _) sp.le
  refine ⟨cs,?_⟩
  dsimp only [h] at *
  nlinarith only [paid]
end LongTails.Proofs.SeparableLogisticRepeatedRank
