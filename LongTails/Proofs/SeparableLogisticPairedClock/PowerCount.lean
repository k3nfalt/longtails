import LongTails.Proofs.SeparableLogisticPairedClock.Budget
import Mathlib.Data.Nat.Choose.Bounds

open Real

namespace LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
noncomputable section

lemma box {b d:ℕ}{X:ℝ}(xn:0≤X)(side:X*(d:ℝ)≤b):
    X^d≤((b+d).choose d:ℝ):=by
  have f:((d.factorial):ℝ)≤(d:ℝ)^d:=by exact_mod_cast Nat.factorial_le_pow d
  have h:=Nat.pow_le_choose (α:=ℝ) d (b+d)
  have eq:b+d+1-d=b+1:=by omega
  rw [eq] at h
  apply le_trans _ h
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos d)]
  calc
    _ ≤ X^d*(d:ℝ)^d:=mul_le_mul_of_nonneg_left f (pow_nonneg xn _)
    _ = (X*(d:ℝ))^d:= (mul_pow ..).symm
    _ ≤ ((b+1:ℕ):ℝ)^d:=pow_le_pow_left₀ (mul_nonneg xn (Nat.cast_nonneg _)) (by push_cast;linarith only [side]) _
lemma pairs {b m K:ℕ}{X:ℝ}(mp:0<m)(kp:0<K)(xn:0≤X)
    (one:X*(2*m-1:ℕ)≤(b:ℝ))(two:(K:ℝ)*(2*m-1:ℕ)≤(b:ℝ)):
    X^m≤((b+(2*m-1)).choose (2*m-1):ℝ)/(K:ℝ)^(m-1):=by
  let V:=max X (K:ℝ)
  have vp:0≤V:=le_trans xn (le_max_left ..)
  have side:V*((2*m-1:ℕ):ℝ)≤b:=by
    rcases le_total X (K:ℝ) with h|h
    · simpa [V,max_eq_right h] using two
    · simpa [V,max_eq_left h] using one
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr kp) _)).mpr
  apply le_trans _ (box vp side)
  rw [show 2*m-1=m+(m-1) by omega,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ xn (le_max_left ..) _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) _) (by positivity) (pow_nonneg vp _)

lemma decay {c r:ℝ}(rr:2≤r)(fit:10*r≤c):
    let ρ:=-log (1-(3*r-2)/c)
    0<ρ ∧ ρ≤1 ∧ ρ*c≤6*r:=by
  intro ρ
  have cp:0<c:=by linarith only [rr,fit]
  let a:=(3*r-2)/c
  have ap:0<a:=div_pos (by linarith only [rr]) cp
  have al:a≤1/2:=by dsimp only [a];rw [div_le_iff₀ cp];linarith only [rr,fit]
  have qp:0<1-a:=by linarith only [al]
  have neg:0<ρ:=neg_pos.mpr (log_neg qp (by linarith only [ap]))
  have ub:=one_sub_inv_le_log_of_pos qp
  have diff:(1-a)⁻¹-1≤2*a:=by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ qp]
    nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr al)]
  have rel:ρ≤2*a:=by change -log (1-a)≤2*a;linarith only [ub,diff]
  have eq:a*c=3*r-2:=div_mul_cancel₀ _ cp.ne'
  refine ⟨neg,by linarith only [rel,al],?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right rel cp.le,eq]
lemma scales {c S:ℝ}{m:ℕ}(mp:0<m)(c64:64≤c)
    (fit:10*((2*m:ℕ):ℝ)≤c)(cash:8*((2*m:ℕ):ℝ)*(1+log c)≤S):
    let r:=2*m
    let ρ:=-log (1-(3*(r:ℝ)-2)/c)
    let b:=⌊(2*S-(r:ℝ)*log c-log 256)/ρ⌋₊
    let K:=⌈log c/ρ⌉₊
    let d:=r-1
    (S*c/(16*(r:ℝ)^2))^m≤((b+d).choose d:ℝ)/(K:ℝ)^(m-1):=by
  intro r ρ b K d
  have rr:2≤(r:ℝ):=by exact_mod_cast (show 2≤r by dsimp [r];omega)
  have cp:0<c:=by linarith only [c64]
  have rp:0<(r:ℝ):=by linarith only [rr]
  have lp:0<log c:=log_pos (by linarith only [c64])
  have ls:log 256≤8:=by rw [show (256:ℝ)=2^8 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];nlinarith only [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  obtain ⟨pp,pl,pc⟩:=decay rr fit
  change 0<ρ at pp
  change ρ≤1 at pl
  change ρ*c≤6*(r:ℝ) at pc
  change 8*(r:ℝ)*(1+log c)≤S at cash
  have sl:0<S:=by nlinarith only [cash,rr,mul_nonneg rp.le lp.le]
  have bd:S/(2*ρ)≤(b:ℝ):=by
    have f:=Nat.lt_floor_add_one ((2*S-(r:ℝ)*log c-log 256)/ρ)
    change (2*S-(r:ℝ)*log c-log 256)/ρ<(b:ℝ)+1 at f
    rw [div_lt_iff₀ pp] at f
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [f,cash,ls,rr,pl,mul_nonneg rp.le lp.le]
  have nn:(d:ℝ)≤r:=by exact_mod_cast (Nat.sub_le r 1)
  have xs:0≤S*c/(16*(r:ℝ)^2):=by positivity
  have side:S*c/(16*(r:ℝ)^2)*(d:ℝ)≤b:=by
    apply (mul_le_mul_of_nonneg_left nn xs).trans
    apply le_trans _ bd
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left pc (show 0≤S*(r:ℝ) by positivity),mul_nonneg sl.le (sq_nonneg (r:ℝ))]
  have kp:0<K:=Nat.ceil_pos.mpr (div_pos lp pp)
  have kc:(K:ℝ)≤log c/ρ+1:=(Nat.ceil_lt_add_one (div_nonneg lp.le pp.le)).le
  have other:(K:ℝ)*(d:ℝ)≤b:=by
    apply (mul_le_mul kc nn (Nat.cast_nonneg _) (by positivity)).trans
    apply le_trans _ bd
    rw [le_div_iff₀ (by positivity)]
    have id:(log c/ρ+1)*(r:ℝ)*(2*ρ)=2*log c*r+2*r*ρ:=by field_simp
    rw [id]
    nlinarith only [cash,mul_le_mul_of_nonneg_left pl rp.le,mul_nonneg lp.le rp.le]
  exact pairs mp kp xs side other

end
end LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
