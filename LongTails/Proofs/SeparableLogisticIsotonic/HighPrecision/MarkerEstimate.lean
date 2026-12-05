import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPotential
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Execution

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice

lemma costScalar {a y:ℝ} (ap:0<a) (A:1≤Real.log a) (yp:1≤y) :
    Real.log a+Real.log (Real.log a)+1≤y*Real.exp (a*Real.exp (-y)) := by
  let L:=Real.log a
  have lp:0<L:=zero_lt_one.trans_le A
  have y0:0≤y:=zero_le_one.trans yp
  have le:Real.log L≤L-1:=Real.log_le_sub_one_of_pos lp
  have xe:Real.exp (L-y)=a*Real.exp (-y):=by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log ap]
  by_cases big:L≤y
  · have paid:=Real.add_one_le_exp (a*Real.exp (-y))
    have z:Real.exp (L+Real.log L-y)=(a*Real.exp (-y))*L:=by
      rw [show L+Real.log L-y=(L-y)+Real.log L by ring,Real.exp_add,xe,Real.exp_log lp]
    have lin:=Real.add_one_le_exp (L+Real.log L-y)
    rw [z] at lin
    have pos:0≤a*Real.exp (-y):=mul_nonneg ap.le (Real.exp_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_left paid y0,mul_le_mul_of_nonneg_left big pos,lin]
  · have d:0≤L-y:=sub_nonneg.mpr (le_of_not_ge big)
    have t:=Real.add_one_le_exp (L-y)
    have e:=Real.exp_le_exp.mpr t
    rw [Real.exp_add,xe] at e
    have ez:2≤Real.exp 1:=by linarith only [Real.add_one_le_exp 1]
    have p:=mul_le_mul_of_nonneg_left t (Real.exp_pos 1).le
    rw [xe] at p
    have enough:y*(L-y+1)≥L:=by nlinarith only [mul_nonneg (show 0≤y-1 by linarith) d]
    have h:=mul_le_mul_of_nonneg_right ez lp.le
    nlinarith only [mul_le_mul_of_nonneg_left e y0,mul_le_mul_of_nonneg_right p y0,
      mul_le_mul_of_nonneg_left enough (Real.exp_pos 1).le,le,h]

lemma markerExponent {R x u D:ℝ} (hi:1<R) (xp:0<x) (xs:x≤1/4) (cost:0<D)
    (fee:D≤(-Real.log x)*Real.exp ((2*x*(1-x))*Real.log R)) (limit:1/((R-1)*D)≤u) :
    x^u+R^(-(1+2*x*(1-x)))≤1 := by
  let E:=Real.exp ((2*x*(1-x))*Real.log R)
  have e1:1≤E:=Real.one_le_exp (by nlinarith only [mul_nonneg (mul_nonneg xp.le (show 0≤1-x by linarith)) (Real.log_nonneg hi.le)])
  have ep:0<E:=Real.exp_pos _
  have rp:=zero_lt_one.trans hi
  let b:=R^(-(1+2*x*(1-x)))
  have bid:b=1/(R*E):=by
    dsimp only [b,E]
    rw [Real.rpow_neg rp.le,Real.rpow_add rp,Real.rpow_one,Real.rpow_def_of_pos rp,one_div,mul_comm (Real.log R)]
  have lin:0<(R-1)*D:=mul_pos (sub_pos.mpr hi) cost
  have u0:0≤u:=(one_div_pos.mpr lin).le.trans limit
  have ln:0≤ -Real.log x:=(Real.log_neg xp (by linarith)).le |> neg_nonneg.mpr
  have one:1≤u*((R-1)*D):=(div_le_iff₀ lin).mp limit
  have reserve:1≤(u*(-Real.log x))*(R*E-1):=by
    have h:=mul_le_mul_of_nonneg_left fee (show 0≤u*(R-1) by positivity)
    change D≤(-Real.log x)*E at fee
    change u*(R-1)*D≤u*(R-1)*((-Real.log x)*E) at h
    nlinarith only [one,h,mul_nonneg (mul_nonneg u0 ln) (sub_nonneg.mpr e1)]
  have paid : 1+u*(-Real.log x)≤Real.exp (u*(-Real.log x)):=by linarith only [Real.add_one_le_exp (u*(-Real.log x))]
  have re:1<R*E:=by nlinarith only [hi,mul_le_mul_of_nonneg_left e1 rp.le]
  have xeq:x^u=1/Real.exp (u*(-Real.log x)):=by
    rw [Real.rpow_def_of_pos xp,one_div,←Real.exp_neg];congr 1;ring
  change x^u+b≤1
  rw [xeq,bid,div_add_div _ _ (Real.exp_pos _).ne' (mul_pos rp ep).ne',div_le_one (mul_pos (Real.exp_pos _) (mul_pos rp ep))]
  nlinarith only [reserve,mul_le_mul_of_nonneg_right paid (sub_nonneg.mpr re.le)]

lemma logPrice {R:ℝ} (Rp:0<R) (high:64≤Real.log R) :
    let a:=(3/2:ℝ)*Real.log R
    let D:=Real.log a+Real.log (Real.log a)+1
    let u:=1/((R-1)*D)
    2≤R ∧ 0≤u ∧ (2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1 ∧
      ∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1 := by
  intro a D u
  have lp:0<Real.log R:=by linarith only [high]
  have R2:2≤R:=by linarith only [Real.log_le_sub_one_of_pos Rp,high]
  have ap:0<a:=mul_pos (by norm_num) lp
  have a0:1≤Real.log a:=by
      apply (Real.exp_le_exp).mp
      rw [Real.exp_log ap]
      dsimp only [a];linarith only [Real.exp_one_lt_d9,high]
  have loga:=zero_lt_one.trans_le a0
  have D1:1≤D:=by dsimp [D];linarith only [Real.log_nonneg a0,a0]
  have dp:=zero_lt_one.trans_le D1
  have rminus:0<R-1:=by linarith
  have up:0≤u:=by dsimp only [u];positivity
  refine ⟨R2,up,?_,?_⟩
  · have ru:0≤(1/3:ℝ)^u:=Real.rpow_nonneg (by norm_num) _
    have ru1:(1/3:ℝ)^u≤1:=Real.rpow_le_one (by norm_num) (by norm_num) up
    let b:=R^(-(5/4:ℝ))
    have bp:0<b:=Real.rpow_pos_of_pos Rp _
    have weak:(1/3:ℝ)^u*b≤b:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right ru1 bp.le
    have e:Real.exp (Real.log R/4)≥(4:ℝ)*D:=by
      have le:=Real.log_le_sub_one_of_pos loga
      have l:=Real.log_le_sub_one_of_pos ap
      have z:=Real.add_one_le_exp (Real.log R/8)
      have sq:=mul_self_le_mul_self (by linarith only [high] : 0≤Real.log R/8+1) z
      rw [←Real.exp_add,show Real.log R/8+Real.log R/8=Real.log R/4 by ring] at sq
      have ll:=Real.log_le_sub_one_of_pos (show 0<a/16 by positivity)
      rw [Real.log_div ap.ne' (by norm_num),show (16:ℝ)=2^4 by norm_num,Real.log_pow] at ll
      dsimp only [D,a] at *;push_cast at ll
      nlinarith only [sq,le,ll,Real.log_two_lt_d9,high,sq_nonneg (Real.log R-64)]
    have xx:0<Real.log (3/2):=Real.log_pos (by norm_num)
    have xl:1/4≤Real.log (3/2):=by
      have q:=Real.log_le_sub_one_of_pos (show 0<(3/2:ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at q;norm_num at q;linarith only [q]
    have bId:b=1/(R*Real.exp (Real.log R/4)):=by
      dsimp only [b];rw [Real.rpow_neg Rp.le,show (5/4:ℝ)=1+1/4 by norm_num,Real.rpow_add Rp,Real.rpow_one,Real.rpow_def_of_pos Rp,one_div];ring
    have ex:=Real.exp_pos (Real.log R/4)
    have ee:1≤Real.exp (Real.log R/4):=by linarith only [e,D1]
    have hU:u*((R-1)*D)=1:=div_mul_cancel₀ _ (by positivity)
    have cash:1≤(u*Real.log (3/2))*(R*Real.exp (Real.log R/4)-1):=by
      have bill:D≤Real.log (3/2)*Real.exp (Real.log R/4):=by nlinarith only [e,mul_le_mul_of_nonneg_right xl ex.le]
      nlinarith only [hU,mul_le_mul_of_nonneg_left bill (show 0≤u*(R-1) by positivity),
        mul_nonneg (mul_nonneg up xx.le) (sub_nonneg.mpr ee)]
    have paid:=Real.add_one_le_exp (u*Real.log (3/2))
    have word:(2/3:ℝ)^u=1/Real.exp (u*Real.log (3/2)):=by
      rw [show (2/3:ℝ)=(3/2:ℝ)⁻¹ by norm_num,Real.rpow_def_of_pos (by norm_num),Real.log_inv,one_div,←Real.exp_neg];congr 1;ring
    apply (add_le_add le_rfl weak).trans
    rw [word,bId,div_add_div _ _ (Real.exp_pos _).ne' (mul_pos Rp ex).ne',div_le_one (mul_pos (Real.exp_pos _) (mul_pos Rp ex))]
    nlinarith only [cash,mul_le_mul_of_nonneg_right paid (show 0≤R*Real.exp (Real.log R/4)-1 by nlinarith only [R2,mul_le_mul_of_nonneg_left ee Rp.le])]
  · intro x xp xs
    have y1:1≤ -Real.log x:=by
      have l:=Real.log_le_log xp xs
      rw [one_div, Real.log_inv,show (4:ℝ)=2^2 by norm_num,Real.log_pow] at l
      push_cast at l;linarith only [l,Real.log_two_gt_d9]
    have fee:=costScalar ap a0 y1
    rw [neg_neg,Real.exp_log xp] at fee
    have fe:Real.exp (a*x)≤Real.exp ((2*x*(1-x))*Real.log R):=by
      apply Real.exp_le_exp.mpr
      dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_right xs (mul_nonneg xp.le lp.le)]
    exact markerExponent (by linarith) xp xs dp (fee.trans (mul_le_mul_of_nonneg_left fe (by linarith))) le_rfl

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice
open PrefixPrice
open LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic.Balance
open LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate LongTails.Proofs.SeparableLogisticExecution

lemma envelopeBound {A C R u : ℝ} (ap:1≤A) (cp:1≤C)
    (rp:2≤R) (up:0≤u)
    (flat:(2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1)
    (pivot:∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1) :
    (envelope A C:ℝ)+1 ≤ 5*(A*C)^u*R^C := by
  let t:=envelope A C
  obtain ⟨a,unit,pc,cap,book⟩:=bookedEnvelope ap cp
  have result:=refined rp up flat pivot t a (A*C) C unit pc cap book
  have cmp:=Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 (mass a t)))
    (max_le (one_le_mul_of_one_le_of_one_le ap cp) cap) up
  exact result.trans (by unfold weight;rw [mul_assoc];gcongr)

lemma duration {n C ε R u:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε)
    (rp:2≤R) (up:0≤u)
    (flat:(2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1)
    (pivot:∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1) :
    C/(scale n C ε*ε)≤5*(131072*max n (2*C/ε)*C)^u*R^C := by
  exact PrefixPrice.durationFrom np cp ep (by linarith) up (by norm_num) (fun _ ap=>envelopeBound ap cp rp up flat pivot)

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice
