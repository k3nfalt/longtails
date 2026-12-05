import LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor
import LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

namespace LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow
open CentralFactor CentralUnits CentralDesign
open LongTails.Algorithms.SeparableLogisticContactStep

def valid (n ε z C y:ℝ):Prop :=
  let h:=scale n C ε
  h*y*z≤n^2 ∧ h*ε*n*boost z y≤1 ∧ -Real.log ε≤5*z

lemma paid_rows {z y q n h:ℝ} (zp:0<z) (yp:0<y) (qn:0≤q) (raw:donor z y*q^4=h)
    (space:h*y*z≤n^2): (2:ℝ)^56*y^4*q^4≤n^2 := by
  have paid:(2:ℝ)^112*y^4*q^4=h*y*z:=by rw [←raw];unfold donor;field_simp
  have less: (2:ℝ)^56≤(2:ℝ)^112:=pow_le_pow_right₀ (by norm_num) (by decide)
  have step:=mul_le_mul_of_nonneg_right less (mul_nonneg (pow_nonneg yp.le 4) (pow_nonneg qn 4))
  nlinarith only [step,paid,space]

lemma scales {n ε z C y:ℝ} (eq:z=Real.log n) (large:10000000000≤z) (floor:2147483648*z≤C)
    (yl:z^2≤y) (yu:y≤z^4) (np:0<n) (ep:0<ε) (ok:valid n ε z C y):
    let h:=scale n C ε
    let t:=Real.exp (z/100)
    n=t^100 ∧ n≤h ∧ h≤t^200 ∧ h*boost z y≤t^202 ∧
      4096*Real.log (131072*h)+4≤C ∧ Real.log h≤2*z := by
  intro h t
  have zp:0<z:=by linarith only [large]
  have z1:1≤z:=by linarith only [large]
  have yp:= (one_le_pow₀ (n:=2) z1).trans yl
  have nt:n=t^100:=by rw [exp_pow,eq];norm_num [Real.exp_log np]
  have t1:1≤t:=Real.one_le_exp_iff.mpr (by linarith)
  have nn:1≤n:=nt ▸ one_le_pow₀ t1
  have cp:1≤C:=by linarith only [large,floor]
  have ge:n≤h:=(Balance.crossing nn cp ep).1
  have hp:=np.trans_le ge
  have space:=ok.1
  change h*y*z≤n^2 at space
  have sy:1≤y*z:=one_le_mul_of_one_le_of_one_le yp z1
  have hu:h≤n^2:=by nlinarith only [mul_le_mul_of_nonneg_left sy hp.le,space]
  have hi:h≤t^200:=by convert hu using 1;rw [nt,←pow_mul]
  have big:=explicit_threshold large
  have boostCap:boost z y≤t:=(factors (by linarith only [large]) yl yu).2.2.2.1.trans (le_monomial z1 big (by decide))
  have hot:h*boost z y≤t^202:=(mul_le_mul hi boostCap (zero_le_one.trans (factors (by linarith only [large]) yl yu).2.2.1) (pow_nonneg (zero_le_one.trans t1) 200)).trans (by
    rw [←pow_succ];exact pow_le_pow_right₀ t1 (by decide))
  have lh:=Real.log_le_log hp hu;rw [Real.log_pow,←eq] at lh;push_cast at lh
  have tlog:Real.log 131072≤17:=by rw [show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast;linarith only [Real.log_two_lt_d9]
  refine ⟨nt,ge,hi,hot,?_,lh⟩
  rw [Real.log_mul (by norm_num) hp.ne'];linarith only [floor,large,tlog,lh]

lemma amplitude {t S q h:ℝ} (t1:1≤t) (lo:t^100≤h) (qn:0≤q) (sp:1≤S)
    (sc:S≤t) (raw:S*q^4=h): t≤q ∧ q^4≤h := by
  refine ⟨?_,by rw [←raw];simpa only [one_mul] using mul_le_mul_of_nonneg_right sp (pow_nonneg qn 4)⟩
  by_contra! short
  have bad:=mul_lt_mul_of_pos_left (pow_lt_pow_left₀ short qn (by decide : 4≠0)) (zero_lt_one.trans_le sp)
  have paid:=mul_le_mul_of_nonneg_right sc (pow_nonneg (zero_le_one.trans t1) 4)
  have left:t*t^4≤h:=(show t*t^4=t^5 by ring) ▸ (pow_le_pow_right₀ t1 (by decide : 5≤100)).trans lo
  rw [raw] at bad;linarith only [bad,paid,left]

lemma interval {n ε z C y:ℝ} (eq:z=Real.log n) (size:10000000000≤z) (floor:2147483648*z≤C)
    (price:C≤2*y) (yl:z^2≤y) (yu:y≤z^4) (np:0<n) (ep:0<ε)
    (left:11*z≤5*(-Real.log ε)) (right:5*(-Real.log ε)≤19*z) :
    valid n ε z C y := by
  let h:=scale n C ε
  have z1:1≤z:=by linarith only [size]
  have zp:=zero_lt_one.trans_le z1
  have y1:1≤y:=(one_le_pow₀ z1).trans yl
  have yp:=zero_lt_one.trans_le y1
  have nn:1≤n:=(Real.log_nonneg_iff np).mp (by rw [←eq];linarith only [size])
  have cp:1≤C:=by linarith only [floor,z1]
  have pos:=zero_lt_one.trans_le cp
  have hp:=np.trans_le (Balance.crossing nn cp ep).1
  change 0<h at hp
  have tiny:=Real.log_le_log (pow_pos zp 2000000) (explicit_threshold size)
  rw [Real.log_pow,Real.log_exp] at tiny;push_cast at tiny
  have yp4:=Real.log_le_log yp yu
  rw [Real.log_pow] at yp4;push_cast at yp4
  have lc:=Real.log_le_log pos price
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) yp.ne'] at lc
  have rough:Real.log h≤5*z:=by
    rcases CentralBand.crude nn cp ep with same|bd
    · change h=n at same;rw [same,←eq];linarith only [z1]
    · have l:=Real.log_le_log (mul_pos hp ep) bd
      rw [Real.log_mul hp.ne' ep.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) pos.ne'] at l
      linarith only [l,lc,yp4,tiny,right,size,Real.log_two_lt_d9]
  have logk:Real.log 131072≤17:=by rw [show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast;linarith only [Real.log_two_lt_d9]
  have enough:4096*Real.log (131072*h)+4≤C:=by rw [Real.log_mul (by norm_num) hp.ne'];linarith only [floor,rough,logk,size]
  have lim:Real.log h+Real.log y+Real.log z≤2*z ∧
      Real.log h+Real.log ε+z+5*Real.log y+Real.log z≤0:=by
    rcases CrossoverSize.high nn cp ep enough with same|paid
    · change h=n at same;rw [same,←eq];constructor <;> linarith only [tiny,yp4,size,left]
    have bound:=Real.log_le_log (mul_pos (pow_pos hp 21) (pow_pos ep 11)) paid
    rw [Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ ep.ne'),
      Real.log_mul (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) (pow_ne_zero _ pos.ne')] at bound
    simp only [Real.log_pow] at bound;push_cast at bound
    constructor <;> linarith only [bound,tiny,yp4,lc,size,left,right,Real.log_two_lt_d9]
  refine ⟨?_,?_,by linarith only [right,size]⟩
  · apply (Real.log_le_log_iff (mul_pos (mul_pos hp yp) zp) (sq_pos_of_pos np)).mp
    rw [Real.log_mul (mul_pos hp yp).ne' zp.ne',Real.log_mul hp.ne' yp.ne',Real.log_pow,←eq];exact lim.1
  · apply (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos hp ep) np) (mul_pos (pow_pos yp 5) zp)) zero_lt_one).mp
    change Real.log (h*ε*n*(y^5*z))≤Real.log 1
    rw [Real.log_mul (mul_pos (mul_pos hp ep) np).ne' (mul_pos (pow_pos yp 5) zp).ne',
      Real.log_mul (pow_pos yp 5).ne' zp.ne',Real.log_mul (mul_pos hp ep).ne' np.ne',
      Real.log_mul hp.ne' ep.ne',Real.log_pow,←eq,Real.log_one]
    push_cast;linarith only [lim.2]

end LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow
