import LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeBank
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource.PriceTree

structure Window (n C ε z Z:ℝ) (d:ℕ) : Prop where
  large : 10000000000≤z
  pop : 0<n
  log : z=Real.log n
  acc : 0<ε
  precision : 4*Z= -Real.log ε
  deep : 6*z≤4*Z
  width : 32*Z≤(2:ℝ)^d*z
  size : 1125899906842624*(10:ℝ)^d*Real.log Z≤z
  floor : 8589934592*((2:ℝ)^d)^2*Z≤C
  top : C≤2*z^4

variable {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d)
local notation "m" => Real.exp Z
local notation "h" => scale m C ε

include X in
lemma basic :
    10000000000≤Z ∧ 1≤Real.log Z ∧ z≤Z ∧ (2:ℝ)^d≤(10:ℝ)^d ∧
    (2:ℝ)^d≤z/1125899906842624 ∧ 2147483648*Z≤C ∧ n≤m ∧
    CalendarNumbers.Window m C ε Z:=by
  have zpos:0≤z:=by linarith only [X.large]
  have zz:z≤Z:=by linarith only [X.deep,zpos]
  have low:=X.large.trans zz
  have lg:1≤Real.log Z:=by
    rw [Real.le_log_iff_exp_le (by linarith only [low])]
    linarith only [Real.exp_one_lt_d9,low]
  have sd: (2:ℝ)^d≤10^d:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have zsize:=X.size
  have cash:=mul_le_mul_of_nonneg_left lg (show 0≤1125899906842624*(10:ℝ)^d by positivity)
  have bound:(2:ℝ)^d≤z/1125899906842624:=by linarith only [sd,cash,zsize]
  have cf:2147483648*Z≤C:=by nlinarith only [X.floor,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) (one_le_pow₀ (by norm_num:(1:ℝ)≤2) : 1≤(2:ℝ)^d)) (zz.trans' zpos),low]
  have nm:n≤m:=by rw [←Real.exp_log X.pop,←X.log];exact Real.exp_le_exp.mpr zz
  refine ⟨low,lg,zz,sd,bound,cf,nm,low,(Real.log_exp _).symm,Real.exp_pos _,X.acc,?_,?_,cf,?_⟩
  · linarith only [X.precision,low]
  · linarith only [X.precision,low]
  · exact X.top.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zpos zz 4) (by norm_num))

include X in
lemma compareFor {P:ℝ} (topP:P≤2*z^4) :
    let g:=scale n C ε
    m≤g ∧ h≤2*g ∧ n≤h ∧ h*ε*n≤1 ∧ Real.log h≤4*Z ∧ n*P≤h ∧ 1024≤h:=by
  intro g
  obtain ⟨low,_,zz,_,_,_,nm,virtual⟩:=basic X
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have Zp:=zp.trans_le zz
  have en:Real.exp z=n:=by rw [X.log,Real.exp_log X.pop]
  have n1:1≤n:=en ▸ Real.one_le_exp_iff.mpr zp.le
  have m1:1≤m:=Real.one_le_exp_iff.mpr Zp.le
  have c1:1≤C:=by linarith only [virtual.floor,low]
  obtain ⟨_,mh,_,acc,logh⟩:=CalendarWindow.bounds virtual.log virtual.large virtual.pop virtual.acc virtual.left virtual.right virtual.floor virtual.top
  have eps:ε=Real.exp (-4*Z):=by rw [show -4*Z=Real.log ε by linarith only [X.precision],Real.exp_log X.acc]
  have mp:=Real.exp_pos Z
  have nn:131072<m^2:=by
    have one:=Real.add_one_le_exp Z
    nlinarith only [one,low,mul_nonneg mp.le (show 0≤m-1 by linarith only [m1])]
  have id:m^2*m^2*ε=1:=by rw [eps,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add];norm_num;ring
  obtain ⟨ng,gcross,_⟩:=Balance.crossing n1 c1 X.acc
  have gp:0<g:=X.pop.trans_le ng
  have mmin:m≤g:=by
    by_contra! small
    have smallsq:=pow_le_pow_left₀ gp.le small.le 2
    have gl:=CrossoverSize.low n1 c1 X.acc
    change 1≤131072*g^2*ε at gl
    nlinarith only [gl,id,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right nn (sq_pos_of_pos mp)) X.acc,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left smallsq (by norm_num:(0:ℝ)≤131072)) X.acc.le]
  have cmp:=PrecisionInterior.trial m1 c1 X.acc mmin gcross
  have hp:=mp.trans_le mh
  have t1:1≤Real.exp (Z/100)^40:=one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
  have epsbound: h*ε*n≤1:=by
    calc
      _ ≤ h*ε*m:=mul_le_mul_of_nonneg_left nm (mul_pos hp X.acc).le
      _ ≤ h*ε*m*Real.exp (Z/100)^40:=le_mul_of_one_le_right (mul_nonneg (mul_pos hp X.acc).le mp.le) t1
      _ ≤ _:=acc
  have cap:2*z^4≤Real.exp (z/2):=by
    have poly:=CentralUnits.le_monomial z1 (CentralUnits.explicit_threshold X.large) (k:=5) (by decide)
    have h1:2*z^4≤z^5:=by nlinarith only [mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
    exact (h1.trans poly).trans (Real.exp_le_exp.mpr (by linarith only [zp.le]))
  have price:n*P≤m:=by
    calc
      _ ≤ Real.exp z*Real.exp (z/2):=en ▸ mul_le_mul_of_nonneg_left (topP.trans cap) (Real.exp_pos z).le
      _ = Real.exp (z+z/2):=(Real.exp_add ..).symm
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith only [X.deep])
  exact ⟨mmin,cmp,nm.trans mh,epsbound,logh,price.trans mh,(by linarith only [Real.add_one_le_exp Z,low]:1024≤m).trans mh⟩

include X in
lemma compare :
    let g:=scale n C ε
    m≤g ∧ h≤2*g ∧ n≤h ∧ h*ε*n≤1 ∧ Real.log h≤4*Z ∧ n*C≤h ∧ 1024≤h:=by
  exact compareFor X X.top

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
