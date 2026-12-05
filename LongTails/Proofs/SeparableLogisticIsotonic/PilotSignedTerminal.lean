import LongTails.Proofs.SeparableLogisticIsotonic.PilotSignedCutoff
import LongTails.Proofs.SeparableLogisticIsotonic.TerminalDose

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma signedPilot {S a H H0 q P E T b k:ℝ} (sp:0<S) (ap:0<a) (hp:0<H) (ha:H≤a)
    (qp:0<q) (bp:0<b) (quarter:1/4≤k) (unit:k≤1) (actual:0≤P)
    (size:P≤2*S) (old:E≤H0*P) (square:P^2≤q*E) (slack:q*(H0*P-E)≤2*S*a)
    (debit:-(a*(a-H))≤T) (credit:T≤a*(a-H)) (X:Dose S a H0 q b)
    (cash:64*(S+a)≤q*H) (clear:16*H0≤H) (small:b≤a) (energy:4*b^2≤a*H):
    ∃ x y d:ℝ,0<x ∧ x≤b ∧ min b (H/16)≤x ∧ a/2≤a+y ∧ a+y≤3*a ∧
      0<d ∧ d≤1 ∧ ((a+y)*d)^2=a^2+2*a*y-k*x^2 ∧
      (2*a-H)*(x+y)=T+2*a*x ∧
      H0*(P+x)≤E+k*x^2 ∧ E+k*x^2≤(P+x)*((a+y)*d^2) ∧
      (P+x)*(P+x+(a+y))≤q*(E+k*x^2):=by
  have z:0<H/16:=by positivity
  have kp:0<k:=by linarith only [quarter]
  have init:E≤(H/16)*P:=by nlinarith only [old,mul_le_mul_of_nonneg_right clear actual]
  obtain ⟨x,xp,xb,limit,mode⟩:=cutAtHeight bp z unit init
  have lower:min b (H/16)≤x:=mode.elim (fun v=>v ▸ min_le_left ..) (fun v=>(min_le_right ..).trans v.1)
  let y:=(T+H*x)/(2*a-H)
  have dp:0<2*a-H:=by linarith only [ap,ha]
  have yf:(2*a-H)*y=T+H*x:=by dsimp [y];rw [mul_comm,div_mul_cancel₀ _ dp.ne']
  have vsmall:4*(k*x^2)≤a*H:=by
    nlinarith only [energy,pow_le_pow_left₀ xp.le xb 2,mul_le_mul_of_nonneg_right unit (sq_nonneg x)]
  obtain ⟨lo,hi,d,dr,du,eq,tilt⟩:=signedMarker ap hp ha xp.le debit credit vsmall
    (mul_nonneg kp.le (sq_nonneg _)) (xb.trans small) yf
  have flat:E+k*x^2≤(P+x)*((a+y)*d^2):=by
    nlinarith only [limit,mul_le_mul_of_nonneg_right tilt (add_nonneg actual xp.le),
      mul_pos hp (add_pos_of_nonneg_of_pos actual xp)]
  refine ⟨x,y,d,xp,xb,lower,lo,hi,dr,du,eq,by nlinarith only [yf],?_,flat,?_⟩
  · rcases mode with rfl | ⟨_,full⟩
    · apply le_of_mul_le_mul_left (a:=q) _ qp
      nlinarith only [slack,X.square,mul_le_mul_of_nonneg_right X.base (mul_nonneg qp.le xp.le),
        mul_le_mul_of_nonneg_right quarter (mul_nonneg qp.le (sq_nonneg x)),mul_nonneg sp.le ap.le,
        mul_nonneg qp.le (sq_nonneg x)]
    · nlinarith only [full,mul_le_mul_of_nonneg_right clear (add_nonneg actual xp.le)]
  · rcases mode with rfl | ⟨_,full⟩
    · have mass:P*(a+y)+x*(2*P+x+(a+y))≤6*S*a+4*x*(S+a):=by
        nlinarith only [mul_le_mul_of_nonneg_left hi actual,mul_le_mul_of_nonneg_right size ap.le,
          mul_le_mul_of_nonneg_right size xp.le,mul_le_mul_of_nonneg_right small xp.le,
          mul_le_mul_of_nonneg_right hi xp.le]
      nlinarith only [mass,square,X.square,mul_le_mul_of_nonneg_right X.linear xp.le,
        mul_le_mul_of_nonneg_right quarter (mul_nonneg qp.le (sq_nonneg x)),mul_nonneg sp.le ap.le,
        mul_nonneg xp.le ap.le,mul_nonneg xp.le sp.le]
    · have ht:P+x+(a+y)≤q*(H/16):=by linarith only [size,hi,xb,small,cash,sp,ap]
      rw [full]
      nlinarith only [mul_le_mul_of_nonneg_left ht (add_nonneg actual xp.le)]

lemma liveScale {A q S a H H0 b:ℝ} (large:(2:ℝ)^20≤A) (active:A^20≤q)
    (ap:0<a) (sp:0<S) (bp:0<b) (record:S≤A^8*a) (height:a≤A^11*H)
    (hard:q*H0≤S+a) (X:Dose S a H0 q b):
    64*(S+a)≤q*H ∧ 16*H0≤H ∧ b≤a ∧ 4*b^2≤a*H:=by
  have one:1≤A:=by linarith only [large]
  have pos:=zero_lt_one.trans_le one
  have qp:0<q:=(pow_pos pos _).trans_le active
  have hp:0<H:=pos_of_mul_pos_right (ap.trans_le height) (pow_nonneg pos.le 11)
  have one8:1≤A^8:=one_le_pow₀ one
  have bound:S+a≤2*A^8*a:=by nlinarith only [record,mul_le_mul_of_nonneg_right one8 ap.le]
  have enough (c:ℝ) (cm:c≤2^20) (cn:0≤c):c*A^8*a≤q*H:=by
    have i:=mul_le_mul_of_nonneg_left height (mul_nonneg cn (pow_nonneg pos.le 8))
    have j:=mul_le_mul_of_nonneg_right (cm.trans large) (mul_nonneg (pow_nonneg pos.le 19) hp.le)
    nlinarith only [i,j,mul_le_mul_of_nonneg_right active hp.le]
  have cash:64*(S+a)≤q*H:=by linarith only [bound,enough 128 (by norm_num) (by norm_num)]
  have clear:16*H0≤H:=by
    apply le_of_mul_le_mul_left (a:=q) _ qp
    nlinarith only [hard,cash,sp,ap]
  have qa:65536*A^8≤q:=by
    have h:65536≤A^12:=by linarith only [large,pow_le_pow_right₀ one (by decide:1≤12)]
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg pos.le 8),active]
  rcases X.upper with sq|lin
  · have prod:q*b^2≤65536*A^8*a^2:=by nlinarith only [sq,mul_le_mul_of_nonneg_right record ap.le]
    have ba:b≤a:=le_of_sq_le_sq (le_of_mul_le_mul_left (a:=q) (by
      nlinarith only [prod,mul_le_mul_of_nonneg_right qa (sq_nonneg a)]) qp) ap.le
    refine ⟨cash,clear,ba,?_⟩
    apply le_of_mul_le_mul_left (a:=q) _ qp
    nlinarith only [prod,mul_le_mul_of_nonneg_right (enough 262144 (by norm_num) (by norm_num)) ap.le]
  · have bh:4*b≤H:=by
      apply le_of_mul_le_mul_left (a:=q) _ qp
      nlinarith only [lin,bound,enough 16384 (by norm_num) (by norm_num)]
    have ba:b≤a:=by
      apply le_of_mul_le_mul_left (a:=q) _ qp
      nlinarith only [lin,bound,mul_le_mul_of_nonneg_right qa ap.le,mul_nonneg (pow_nonneg pos.le 8) ap.le]
    exact ⟨cash,clear,ba,by nlinarith only [mul_le_mul_of_nonneg_right bh bp.le,mul_le_mul_of_nonneg_left ba hp.le]⟩

end
end LogisticRenewal.MixedPilot
