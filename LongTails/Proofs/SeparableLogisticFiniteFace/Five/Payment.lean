import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Ledger
import LongTails.Proofs.SeparableLogisticFirstCollision
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five

lemma terminalSlope {c a p κ:ℝ} (cu:c≤39/7+1/10^15) (ap:0<a) (ang:a≤(1+p)/2)
    (pk:p≤κ) (kp:0≤κ) (ku:κ≤1/10^15) (lp:0≤c-1/a) :
    (c-1/a)*(9/4-a)+max 0 (-p)+max 0 (1/2-a)≤(c-2)*(7/4)+100*κ := by
  have id:(c-1/a)*(9/4-a)-(c-2)*(7/4)=(a-1/2)*((9/2)/a-c):=by field_simp;ring
  have top:a≤501/1000:=by linarith only [ang,pk,ku]
  have bot: (861/100:ℝ)≤(9/2)/a:=(le_div_iff₀ ap).mpr (by linarith only [top])
  have lo:3≤(9/2)/a-c:=by linarith only [bot,cu]
  have au:1/a≤c:=by linarith only [lp]
  have hi:(9/2)/a-c≤100:=by rw [show (9/2:ℝ)/a=(9/2)*(1/a) by ring];linarith only [au,cu]
  rcases le_total a (1/2:ℝ) with low|high
  · have gain:=mul_le_mul_of_nonpos_left lo (sub_nonpos.mpr low)
    rw [max_eq_right (sub_nonneg.mpr low)]
    rcases le_total 0 p with pos|neg
    · rw [max_eq_left (neg_nonpos.mpr pos)];linarith only [id,gain,kp,low]
    · rw [max_eq_right (neg_nonneg.mpr neg)];linarith only [id,gain,kp,ang]
  · have extra:=mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr high)
    rw [max_eq_left (sub_nonpos.mpr high),max_eq_left (show -p≤0 by linarith only [ang,high])]
    linarith only [extra,id,ang,pk,kp]

lemma terminalPrice {c a p κ M h W A:ℝ} (cu:c≤39/7+1/10^15) (ap:0<a) (ang:a≤(1+p)/2)
    (pk:p≤κ) (kp:0≤κ) (ku:κ≤1/10^15) (lp:0≤c-1/a)
    (md:5/2≤M) (mc:M≤250) (a0:0≤A) (hp:0≤h) (hu:h≤1/100000)
    (tangent:(M-c*h)^2≤(c-1/a)*(W-a+2*h))
    (ledger:(c-1/a)*(W-(9/4-A)-3*A/4)+(M-5/2)/4000≤M^2-25/4) :
    (M-5/2)/4000+A/8+max 0 (-p)+max 0 (1/2-a)≤(7/4)*(c-39/7)+3000*(κ+h) := by
  have c0:0≤c:=(by positivity:0≤1/a).trans (by linarith only [lp])
  have ch:2*M*c*h≤2790*h:=by
    apply mul_le_mul_of_nonneg_right _ hp
    nlinarith only [mul_le_mul_of_nonneg_right mc c0,cu]
  have lu:c-1/a≤6:=by linarith only [cu,(by positivity : 0≤1/a)]
  have short: (M-5/2)/4000+(c-1/a)*A/4≤(c-1/a)*(9/4-a)-25/4+2802*h:=by
    nlinarith only [ledger,tangent,ch,sq_nonneg (c*h),mul_le_mul_of_nonneg_right lu hp]
  have rich:1/2≤c-1/a:=by
    by_contra! poor
    nlinarith only [short,md,hu,mul_nonneg lp a0,mul_nonneg lp ap.le,poor]
  have init:=mul_le_mul_of_nonneg_right rich a0
  have slope:=terminalSlope cu ap ang pk kp ku lp
  nlinarith only [short,init,slope,kp,hp]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma contact (rule:ExactFee) (x:Fin 5→E) (U:E) {B c m κ h:ℝ} (t:ℕ) (ht:1≤t)
    (bn:3000≤B) (heat:500000≤B*m) (uc:‖U‖^2≤c) (cu:c≤39/7+1/10^15)
    (sz:∀j,‖x j‖≤1) (sep:∀j,1≤⟪U,x j⟫) (i j:Fin 5) (ij:i≠j)
    (pk:⟪x i,x j⟫≤κ) (kp:0≤κ) (ku:κ≤1/10^15) (hp:0≤h) (hu:h≤1/100000)
    (pi:⟪point x B t,x i⟫≤h) (pj:⟪point x B t,x j⟫≤h) (cap:total x B t≤250)
    (live:∀s,1≤s→s<t→m≤∑j,weight x B s j) :
    let e:=(1/2:ℝ) • (x i+x j)
    let A:=9/4-‖point x B 1-e‖^2
    (total x B t-5/2)/4000+A/8+max 0 (-⟪x i,x j⟫)+max 0 (1/2-‖e‖^2)≤
      (7/4)*(c-39/7)+3000*(κ+h) := by
  intro e A
  let P:=point x B t
  let M:=total x B t
  have us:1≤⟪U,e⟫:=by dsimp only [e];rw [real_inner_smul_right,inner_add_right];linarith only [sep i,sep j]
  have hot:⟪P,e⟫≤h:=by dsimp only [P,e];rw [real_inner_smul_right,inner_add_right];linarith only [pi,pj]
  have sp:M≤⟪U,P⟫:=by
    have z:=LongTails.Proofs.SeparableLogisticFiniteFace.mixRead x U (coeff x B t) (coeff_nonneg x B t) sep
    simpa only [LongTails.Proofs.SeparableLogisticFiniteFace.mix,←point_eq,M,P,total] using z
  have M0:5/2≤M:=(startTotal x B) ▸ total_mono x B ht
  have ap:0<‖e‖^2:=by
    apply sq_pos_of_pos;apply norm_pos_iff.mpr;intro z;rw [z,inner_zero_right] at us;linarith only [us]
  have aa:‖e‖^2≤(1+⟪x i,x j⟫)/2:=by
    dsimp only [e];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),mul_pow,norm_add_sq_real]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (sz i) 2,pow_le_pow_left₀ (norm_nonneg _) (sz j) 2]
  have tang:=LongTails.Proofs.SeparableLogisticFiniteFace.tangent U P e (by linarith only [M0]:0≤M) ap rfl uc us sp hot hp
    (by nlinarith only [M0,mul_le_mul_of_nonneg_right cu hp,hu]:0≤M-c*h)
  have w:‖P‖^2≤‖P-e‖^2-‖e‖^2+2*h:=by rw [norm_sub_sq_real];linarith only [hot]
  have A0:0≤A:=by
    have q:=LongTails.Proofs.SeparableLogisticFirstCollision.initial x sz B ij
    norm_num at q;dsimp only [A,e];rw [smul_add];linarith only [q]
  have led:=actualLedger rule x U t ht bn heat uc cu sz sep i j ij (pk.trans ku) live
  change (c-1/‖e‖^2)*(‖P-e‖^2-‖point x B 1-e‖^2-3*A/4)+(M-5/2)/4000≤M^2-25/4 at led
  have prev:‖point x B 1-e‖^2=9/4-A:=by dsimp only [A];ring
  rw [prev] at led
  exact terminalPrice cu ap aa pk kp ku tang.1 M0 cap A0 hp hu
    (tang.2.trans (mul_le_mul_of_nonneg_left w tang.1)) led

end LongTails.Proofs.SeparableLogisticFiniteFace.Five
