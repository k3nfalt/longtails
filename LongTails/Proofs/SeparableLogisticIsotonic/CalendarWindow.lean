import LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarWindow
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal

lemma bounds {n C ε z:ℝ} (eq:z=Real.log n) (large:10000000000≤z) (np:0<n) (ep:0<ε)
    (lo:3*z≤ -Real.log ε) (hi:-Real.log ε≤6*z) (cmin:z^2≤C) (cmax:C≤2*z^4):
    let t:=Real.exp (z/100)
    let h:=scale n C ε
    n=t^100 ∧ n≤h ∧ h≤t^302 ∧ h*ε*n*t^40≤1 ∧ Real.log h≤4*z :=by
  intro t h
  let H:=Real.exp (-Real.log ε/2)
  have hp:0<H:=Real.exp_pos _
  have hlog:Real.log H= -Real.log ε/2:=Real.log_exp _
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have t0:0<t:=Real.exp_pos _
  have t1:1≤t:=Real.one_le_exp_iff.mpr (by positivity)
  have nt:n=t^100:=by rw [←Real.exp_nat_mul];norm_num;rw [show 100*(z/100)=z by ring,eq,Real.exp_log np]
  have nn:1≤n:=nt ▸ one_le_pow₀ t1
  have c1:1≤C:=(one_le_pow₀ z1).trans cmin
  have cp:=zero_lt_one.trans_le c1
  have zn: z≤Real.log H:=by rw [hlog];linarith only [lo,zp.le]
  have zh: Real.log H≤3*z:=by rw [hlog];linarith only [hi]
  have Hlo:t^150≤H:=by rw [←Real.exp_nat_mul];apply Real.exp_le_exp.mpr;norm_num;linarith only [lo]
  have Hhi:H≤t^300:=by rw [←Real.exp_nat_mul];apply Real.exp_le_exp.mpr;norm_num;linarith only [hi]
  have nh:n≤H:=nt ▸ (pow_le_pow_right₀ t1 (by decide :100≤150)).trans Hlo
  have H1:=nn.trans nh
  have acc:H^2*ε=1:=by
    rw [show H^2=Real.exp (-Real.log ε) by dsimp only [H];rw [←Real.exp_nat_mul];norm_num;ring,
      Real.exp_neg,Real.exp_log ep,inv_mul_cancel₀ ep.ne']
  have price:32*Real.log H≤C:=by nlinarith only [zh,cmin,large,mul_nonneg zp.le (show 0≤z-96 by linarith only [large])]
  have upper:=PrecisionInterior.upper_scale (n:=H) (C:=C) rfl ((by linarith only [large]:100000≤z).trans zn) price H1 ep le_rfl
    (show H≤H^2 by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr H1)]) acc
  obtain ⟨HH,cross,_⟩:=Balance.crossing H1 c1 ep
  have original:=PrecisionInterior.trial nn c1 ep (nh.trans HH) cross
  have exp:Real.exp (16*Real.log H*Real.sqrt (8*Real.log H/C))≤t:=by
    apply Real.exp_le_exp.mpr
    have lg0:0≤Real.log H:=Real.log_nonneg H1
    have sq:=Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) lg0) cp.le)
    have low:8*Real.log H/C≤(1/10000)^2:=by rw [div_le_iff₀ cp];nlinarith only [zh,cmin,mul_nonneg zp.le (show 0≤z-2400000000 by linarith only [large])]
    have root:Real.sqrt (8*Real.log H/C)≤1/10000:=by nlinarith only [sq,low,Real.sqrt_nonneg (8*Real.log H/C)]
    nlinarith only [mul_le_mul zh root (Real.sqrt_nonneg _) (by linarith only [zp.le]:0≤3*z),zp.le]
  have Ccheap:16*C≤t:=by
    have b:=CentralUnits.le_monomial z1 (CentralUnits.explicit_threshold large) (k:=5) (by decide)
    nlinarith only [b,cmax,mul_le_mul_of_nonneg_right (show 32≤z by linarith only [large]) (pow_nonneg zp.le 4)]
  have big:h≤H*t^2:=by
    change h≤2*scale H C ε at original
    nlinarith only [original,upper,mul_le_mul_of_nonneg_left exp (mul_nonneg cp.le hp.le),
      mul_le_mul_of_nonneg_right Ccheap (mul_nonneg hp.le t0.le)]
  have hm:=mul_le_mul_of_nonneg_right Hhi (pow_nonneg t0.le 2)
  have hcap:h≤t^302:=by calc
    _≤H*t^2:=big
    _≤t^300*t^2:=hm
    _=t^302:=by ring
  have nh':n≤h:=(Balance.crossing nn c1 ep).1
  refine ⟨nt,nh',hcap,?_,?_⟩
  · have ld:n*t^42≤H:=by rw [nt,←pow_add];exact (pow_le_pow_right₀ t1 (by decide :100+42≤150)).trans Hlo
    have ch:=mul_le_mul_of_nonneg_right big (show 0≤ε*n*t^40 by positivity)
    have compare:=mul_le_mul_of_nonneg_right ld (mul_pos hp ep).le
    nlinarith only [ch,compare,acc]
  · have log:=Real.log_le_log (np.trans_le nh') hcap
    rw [Real.log_pow,Real.log_exp] at log;norm_num at log;linarith only [log,zp.le]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarWindow
