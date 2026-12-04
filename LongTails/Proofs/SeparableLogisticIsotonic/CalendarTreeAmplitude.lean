import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeWindow
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource.PriceTree
variable {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d)
local notation "s" => ((2:ℝ)^d)
local notation "powerCost" => ((10:ℝ)^d)
local notation "K" => (Z^8)
local notation "h" => scale (Real.exp Z) C ε
def pitch (H Z:ℝ) (d:ℕ):=Real.exp ((Real.log H-(200*(10:ℝ)^d+32)*Real.log Z)/(4*(2:ℝ)^d))
local notation "q" => pitch h Z d

lemma exponents (d:ℕ) :
    1≤(2:ℝ)^d ∧ (d:ℝ)+1≤(2:ℝ)^d ∧ ((2:ℝ)^d)^2≤(10:ℝ)^d ∧ ((2:ℝ)^d)^3≤(10:ℝ)^d:=by
  have half:(d:ℝ)+1≤(2:ℝ)^d:=by exact_mod_cast Nat.lt_two_pow_self (n:=d)
  refine ⟨one_le_pow₀ (by norm_num),half,?_,?_⟩
  all_goals rw [←pow_mul,Nat.mul_comm d,pow_mul];apply pow_le_pow_left₀ (by norm_num) (by norm_num)

include X in
lemma scaleFacts :
    1≤q ∧ 1≤Real.log q ∧ 1024*s*Real.log Z≤Real.log q ∧ s*Real.log q≤Z ∧
    (200*powerCost+32)*Real.log Z+4*s*Real.log q=Real.log h ∧
    Z^(200*10^d:ℕ)*width K q d=h ∧ Real.log (width K q 0)≤z/4:=by
  obtain ⟨low,lg,zz,_,_,cf,_,virtual⟩:=basic X
  have z1:1≤Z:=by linarith only [low]
  have Zp:=zero_lt_one.trans_le z1
  obtain ⟨s1,_,s2,_⟩:=exponents d
  have sp:=zero_lt_one.trans_le s1
  have a1:1≤powerCost:=one_le_pow₀ (by norm_num)
  obtain ⟨_,_,_,_,logh,_,hh⟩:=compare X
  have hp:0<h:=by linarith only [hh]
  have m1:1≤Real.exp Z:=Real.one_le_exp_iff.mpr Zp.le
  have mh:Real.exp Z≤h:=(Balance.crossing m1 (by linarith only [virtual.floor,low]:1≤C) X.acc).1
  have high:Z≤Real.log h:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Z) mh
  have qlog:Real.log q=(Real.log h-(200*powerCost+32)*Real.log Z)/(4*s):=Real.log_exp _
  have eq:(200*powerCost+32)*Real.log Z+4*s*Real.log q=Real.log h:=by rw [qlog];field_simp;ring
  have unit:Real.log Z≤powerCost*Real.log Z:=le_mul_of_one_le_left (by linarith only [lg]) a1
  have lower:1024*s*Real.log Z≤Real.log q:=by
    apply le_of_mul_le_mul_left (a:=4*s) _ (by positivity)
    nlinarith only [X.size,zz,high,eq,unit,lg,mul_le_mul_of_nonneg_right s2 (zero_le_one.trans lg)]
  have one:1≤Real.log q:=by nlinarith only [lower,one_le_mul_of_one_le_of_one_le s1 lg]
  have qp:0<q:=Real.exp_pos _
  have q1:1≤q:=(Real.log_nonneg_iff qp).mp (zero_le_one.trans one)
  have top:s*Real.log q≤Z:=by nlinarith only [eq,logh,unit,lg,mul_nonneg (zero_le_one.trans a1) (zero_le_one.trans lg)]
  refine ⟨q1,one,lower,top,eq,?_,?_⟩
  · have y:0<span q d:=pow_pos qp _
    have lhs:0<Z^(200*10^d:ℕ)*width K q d:=by dsimp [width];positivity
    apply Real.log_injOn_pos lhs hp
    rw [width,Real.log_mul (pow_ne_zero _ Zp.ne') (pow_ne_zero _ (mul_pos (pow_pos Zp _) y).ne')]
    simp only [span,Real.log_pow,Real.log_mul (pow_ne_zero _ Zp.ne') (pow_ne_zero _ qp.ne')]
    push_cast;linarith only [eq]
  · simp only [width,span,pow_zero,pow_one,Real.log_pow,Real.log_mul (pow_ne_zero _ Zp.ne') qp.ne']
    push_cast
    apply le_of_mul_le_mul_left (a:=s) _ sp
    nlinarith only [top,X.width,X.size,unit,lg,one_le_mul_of_one_le_of_one_le s1 lg,
      mul_le_mul_of_nonneg_right ((one_le_pow₀ (n:=2) s1).trans s2) (zero_le_one.trans lg),
      mul_le_mul_of_nonneg_right (show s≤powerCost by exact_mod_cast Nat.pow_le_pow_left (by decide:2≤10) d) (zero_le_one.trans lg),
      mul_le_mul_of_nonneg_left s1 (by linarith only [X.large]:0≤z)]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
