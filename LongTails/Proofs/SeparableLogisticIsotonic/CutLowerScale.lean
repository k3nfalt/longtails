import LongTails.Proofs.SeparableLogisticIsotonic.CutScalarUpper

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutLowerScale

open LongTails.Algorithms.SeparableLogisticContactStep CutScalarUpper

private noncomputable def W (A c:ℝ):ℝ:=LogisticRenewal.Thermal.envelope A c

lemma growth {n ε C z H:ℝ} (np:1≤n) (ep:0<ε) (cp:1≤C) (hp:0<H) (balance:H^2*ε=1)
    (z0:0≤z) (ze:z≤Real.log n) (zc:z≤C) :
    H*Real.exp (z*Real.sqrt (z/C)/2^30)≤1024*scale n C ε := by
  let h:=scale n C ε
  let A:=131072*h
  let L:=Real.log A
  let g:=1/Real.sqrt C
  let v:=A^(min 1 (g*Real.sqrt L)/2^30)
  obtain ⟨hn,credit,_⟩:=Balance.crossing np cp ep
  change n≤h at hn
  change C≤h*ε*W A C at credit
  have h1:=np.trans hn
  have h0:=zero_lt_one.trans_le h1
  have c0:=zero_lt_one.trans_le cp
  have a1:1≤A:=by dsimp only [A];linarith only [h1]
  have a0:=zero_lt_one.trans_le a1
  have nl:z≤L:=by
    apply ze.trans;apply Real.log_le_log (zero_lt_one.trans_le np)
    dsimp only [A];linarith only [hn,h0]
  have l0:=z0.trans nl
  have sqrtc:=Real.sqrt_pos.mpr c0
  have sqz:Real.sqrt (z/C)≤1:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    rw [Real.sq_sqrt (div_nonneg z0 c0.le),one_pow]
    exact (div_le_one c0).mpr zc
  have low:Real.sqrt (z/C)≤min 1 (g*Real.sqrt L):=by
    apply le_min sqz
    rw [Real.sqrt_div z0]
    dsimp only [g];rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt nl) sqrtc.le
  let Y:=Real.exp (z*Real.sqrt (z/C)/2^30)
  have yy:Y≤v:=by
    apply (Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos a0 _)).mp
    rw [Real.log_exp,Real.log_rpow a0]
    change _≤min 1 (g*Real.sqrt L)/_*L
    have val:=mul_le_mul low nl z0 (by positivity : 0≤min 1 (g*Real.sqrt L))
    linarith only [val,show z*Real.sqrt (z/C)=Real.sqrt (z/C)*z by ring]
  have wpaid:=deficit a1 c0
  change W A C*v^2≤2*A*(1+C) at wpaid
  have cap: C*v^2≤262144*h^2*ε*(1+C):=by
    calc
      _ ≤ h*ε*W A C*v^2:=mul_le_mul_of_nonneg_right credit (sq_nonneg _)
      _ = (h*ε)*(W A C*v^2):=by ring
      _ ≤ (h*ε)*(2*A*(1+C)):=mul_le_mul_of_nonneg_left wpaid (mul_pos h0 ep).le
      _ = _:=by dsimp only [A];ring
  have cap':v^2≤524288*h^2*ε:=by
    apply (mul_le_mul_iff_right₀ c0).mp
    nlinarith only [cap,mul_le_mul_of_nonneg_left (show 1+C≤2*C by linarith only [cp]) (show 0≤262144*h^2*ε by positivity)]
  have sq:(H*v)^2≤(1024*h)^2:=by
    have rr:=mul_le_mul_of_nonneg_left cap' (sq_nonneg H)
    have hh:0≤h^2:=sq_nonneg h
    nlinarith only [rr,congrArg (fun x=>x*h^2) balance,hh]
  exact (mul_le_mul_of_nonneg_left yy hp.le).trans ((sq_le_sq₀ (mul_nonneg hp.le (Real.rpow_nonneg a0.le _)) (by positivity)).mp sq)

end LongTails.Proofs.SeparableLogisticIsotonic.CutLowerScale
