import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeAmplitude
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource.PriceTree
variable {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d)
local notation "sN" => (2^d:ℕ)
local notation "s" => ((2:ℝ)^d)
local notation "A" => (10^d:ℕ)
local notation "powerCost" => ((10:ℝ)^d)
local notation "h" => scale (Real.exp Z) C ε
local notation "q" => pitch h Z d
local notation "V" => width (Z^8) q 0
local notation "K" => (Z^(32*A))
local notation "tune" => (Z^(40*A))

include X in
lemma resources :
    256*(K*V+2)≤n ∧ 65536*tune*K^2*V^sN≤h ∧
    8*Real.log (16+h+K*V^sN)≤tune/K ∧ 2048≤tune ∧ C≤K:=by
  obtain ⟨low,lg,zz,_,_,_,_,virt⟩:=basic X
  obtain ⟨q1,_,_,_,_,raw,logV⟩:=scaleFacts X
  have Z1:1≤Z:=by linarith only [low]
  have Zp:=zero_lt_one.trans_le Z1
  have zp:0<z:=by linarith only [X.large]
  have qp:=zero_lt_one.trans_le q1
  have k1:1≤K:=one_le_pow₀ Z1
  have v1:1≤V:=one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ Z1) (one_le_pow₀ q1))
  have vp:=zero_lt_one.trans_le v1
  have ax:1≤A:=Nat.one_le_pow _ _ (by decide)
  have diff:sN≤A:=Nat.pow_le_pow_left (by decide:2≤10) d
  have s1:1≤sN:=Nat.one_le_pow _ _ (by decide)
  have unit:1≤powerCost*Real.log Z:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) lg
  have klein:Real.log K≤z/100:=by rw [Real.log_pow];push_cast;nlinarith only [X.size,unit]
  have e1: n=Real.exp z:=by rw [X.log,Real.exp_log X.pop]
  have slot:K*V≤Real.exp (z/2):=by
    apply (Real.log_le_log_iff (mul_pos (pow_pos Zp _) vp) (Real.exp_pos _)).mp
    rw [Real.log_mul (pow_ne_zero _ Zp.ne') vp.ne',Real.log_exp]
    linarith only [klein,logV,zp.le]
  have en:768≤Real.exp (z/2):=by linarith only [Real.add_one_le_exp (z/2),X.large]
  have fit:256*(K*V+2)≤n:=by
    rw [e1,show z=z/2+z/2 by ring,Real.exp_add]
    nlinarith only [slot,mul_le_mul_of_nonneg_right en (Real.exp_pos (z/2)).le,en]
  have envelopeWidth:V^sN≤K*width (Z^8) q d:=by
    have zpow:(Z^8)^(4*sN)≤K:=by rw [←pow_mul];apply pow_le_pow_right₀ Z1;omega
    have positive:(q^sN)^4≥0:=by positivity
    have extra:1≤(Z^8)^4:=one_le_pow₀ (one_le_pow₀ Z1)
    have reserve:=le_mul_of_one_le_left positive extra
    simp only [width,span,pow_zero,pow_one,mul_pow,←pow_mul,Nat.mul_comm 4 sN] at *
    rw [show 8*4*sN=8*(sN*4) by omega]
    nlinarith only [mul_le_mul_of_nonneg_right zpow (show 0≤q^(sN*4) by positivity),
      mul_le_mul_of_nonneg_left reserve (pow_nonneg Zp.le (32*A))]
  have wp:=pow_pos vp sN
  have ep:0<width (Z^8) q d:=by dsimp [width,span];positivity
  have U:65536≤Z^(64*A):=by
    have b:=pow_le_pow_right₀ Z1 (show 1≤64*A by omega)
    rw [pow_one] at b;linarith only [low,b]
  have total:65536*tune*K^2*V^sN≤h:=by
    have sub:=mul_le_mul_of_nonneg_left envelopeWidth (show 0≤65536*tune*K^2 by positivity)
    have cost:=mul_le_mul_of_nonneg_right U (show 0≤(Z^(136*A))*width (Z^8) q d by positivity)
    have id:tune*K^2*K=Z^(136*A):=by rw [←pow_mul,←pow_add,←pow_add];congr 1;omega
    have full:Z^(64*A)*Z^(136*A)=Z^(200*A):=by rw [←pow_add];congr 1;omega
    nlinarith only [sub,cost,congrArg (fun x:ℝ=>65536*x*width (Z^8) q d) id,
      congrArg (fun x:ℝ=>x*width (Z^8) q d) full,raw]
  have t1:1≤tune:=one_le_pow₀ Z1
  have cap:K*V^sN≤h:=by
    have b:K≤65536*tune*K^2:=by nlinarith only [k1,t1,mul_le_mul_of_nonneg_right t1 (sq_nonneg K),mul_nonneg (zero_le_one.trans k1) (sub_nonneg.mpr k1)]
    exact (mul_le_mul_of_nonneg_right b wp.le).trans total
  obtain ⟨_,_,_,_,logh,_,hh⟩:=compare X
  have heat:16+h+K*V^sN≤3*h:=by linarith only [cap,hh]
  have lgh:=Real.log_le_log (show 0<16+h+K*V^sN by nlinarith only [hh,mul_nonneg (zero_le_one.trans k1) wp.le]) heat
  rw [Real.log_mul (by norm_num) (by linarith only [hh]:h≠0)] at lgh
  have bound:Z^2≤Z^(8*A):=pow_le_pow_right₀ Z1 (by omega)
  have ratio:tune/K=Z^(8*A):=by
    apply (div_eq_iff (pow_ne_zero _ Zp.ne')).mpr
    rw [←pow_add];congr 1;omega
  have large:Z≤tune:=by simpa using pow_le_pow_right₀ Z1 (show 1≤40*A by omega)
  have ck:C≤K:=by
    have top:=pow_le_pow_right₀ Z1 (show 5≤32*A by omega)
    nlinarith only [virt.top,top,mul_le_mul_of_nonneg_right (show 2≤Z by linarith only [low]) (pow_nonneg Zp.le 4)]
  refine ⟨fit,total,?_,by linarith only [large,low],ck⟩
  rw [ratio]
  nlinarith only [bound,lgh,logh,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3),mul_le_mul_of_nonneg_right (show 64≤Z by linarith only [low]) Zp.le,low]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
