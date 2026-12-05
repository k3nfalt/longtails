import LongTails.Proofs.SeparableLogisticIsotonic.PilotSignedTerminal

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma reserveAt {S a H0 q P E b k y:ℝ} (sp:0<S) (ap:0<a) (qp:0<q) (bp:0<b) (quarter:1/4≤k) (unit:k≤1) (actual:0≤P)
    (size:P≤2*S) (old:E≤H0*P) (square:P^2≤q*E) (slack:q*(H0*P-E)≤4*S*a)
    (yl:-a/4≤y) (yu:y≤2*a) (X:Dose S (2*a) H0 q b) (small:32*b≤a):
    ∃ d:ℝ,0<d ∧ d≤1 ∧ ((a+y)*d)^2=a^2+2*a*y-k*b^2 ∧
      H0*(P+b)<E+k*b^2 ∧ E+k*b^2≤(P+b)*((a+y)*d^2) ∧
      (P+b)*(P+b+(a+y))≤q*(E+k*b^2):=by
  let m:=a+y
  let V:=k*b^2
  let F:=a^2+2*a*y-V
  have vn:0≤V:=mul_nonneg (by linarith only [quarter]) (sq_nonneg b)
  have vu:V≤b^2:=by dsimp [V];nlinarith only [mul_le_mul_of_nonneg_right unit (sq_nonneg b)]
  have mp:0<m:=by dsimp [m];linarith only [yl,ap]
  have floor:a^2/4≤F:=by
    dsimp only [F]
    nlinarith only [mul_le_mul_of_nonneg_left yl ap.le,pow_le_pow_left₀ (show 0≤32*b by positivity) small 2,vu,sq_nonneg b]
  have fp:0<F:=by nlinarith only [floor,sq_pos_of_pos ap]
  let d:=Real.sqrt (F/m^2)
  have dr:0<d:=Real.sqrt_pos.mpr (div_pos fp (sq_pos_of_pos mp))
  have ds:d^2=F/m^2:=Real.sq_sqrt (div_nonneg fp.le (sq_nonneg m))
  have eq:(m*d)^2=F:=by rw [mul_pow,ds,mul_comm (m^2),div_mul_cancel₀ _ (sq_pos_of_pos mp).ne']
  have du:d≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [ds,one_pow,div_le_iff₀ (sq_pos_of_pos mp)];dsimp only [F,m];nlinarith only [sq_nonneg y,vn]
  have slope:a/12≤m*d^2:=by
    apply le_of_mul_le_mul_right (a:=m) _ mp
    have id:m^2*d^2=F:=by simpa only [mul_pow] using eq
    dsimp only [m] at id ⊢
    nlinarith only [id,floor,mul_le_mul_of_nonneg_left yu ap.le]
  have first:H0≤a/12:=by linarith only [X.base,small,ap,bp]
  have vn2:V≤a/12*b:=by nlinarith only [vu,mul_le_mul_of_nonneg_right small bp.le,sq_nonneg b]
  refine ⟨d,dr,du,eq,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left (a:=q) _ qp.le
    nlinarith only [mul_pos sp ap,slack,X.square,mul_le_mul_of_nonneg_right X.base (mul_nonneg qp.le bp.le),
      mul_le_mul_of_nonneg_right quarter (mul_nonneg qp.le (sq_nonneg b)),mul_nonneg sp.le ap.le,mul_nonneg qp.le (sq_nonneg b)]
  · change E+V≤(P+b)*(m*d^2)
    nlinarith only [old,vn2,mul_le_mul_of_nonneg_right first actual,
      mul_le_mul_of_nonneg_left slope (add_nonneg actual bp.le)]
  · have mass:P*(a+y)+b*(2*P+b+(a+y))≤6*S*a+4*b*(S+a):=by
      nlinarith only [mul_le_mul_of_nonneg_left yu actual,mul_le_mul_of_nonneg_right size ap.le,
        mul_le_mul_of_nonneg_right size bp.le,mul_le_mul_of_nonneg_right small bp.le,
        mul_le_mul_of_nonneg_right yu bp.le,sq_nonneg b]
    nlinarith only [mass,square,X.square,mul_le_mul_of_nonneg_right X.linear bp.le,
      mul_le_mul_of_nonneg_right quarter (mul_nonneg qp.le (sq_nonneg b)),mul_nonneg sp.le ap.le,
      mul_nonneg bp.le ap.le,mul_nonneg bp.le sp.le]

lemma reservePilot {S a H H0 q P E T b k:ℝ} (sp:0<S) (ap:0<a) (hp:0<H) (ha:H≤a)
    (qp:0<q) (bp:0<b) (quarter:1/4≤k) (unit:k≤1) (actual:0≤P)
    (size:P≤2*S) (old:E≤H0*P) (square:P^2≤q*E) (slack:q*(H0*P-E)≤4*S*a)
    (debit:-(a*(a-H))≤2*T) (credit:T≤a*(a-H)) (X:Dose S (2*a) H0 q b) (small:32*b≤a):
    ∃ y d:ℝ,a/2≤a+y ∧ a+y≤3*a ∧ 0<d ∧ d≤1 ∧
      ((a+y)*d)^2=a^2+2*a*y-k*b^2 ∧ (2*a-H)*(b+y)=T+2*a*b ∧
      H0*(P+b)<E+k*b^2 ∧ E+k*b^2≤(P+b)*((a+y)*d^2) ∧
      (P+b)*(P+b+(a+y))≤q*(E+k*b^2):=by
  let y:=(T+H*b)/(2*a-H)
  have dp:0<2*a-H:=by linarith only [ap,ha]
  have fund:(2*a-H)*y=T+H*b:=by dsimp [y];rw [mul_comm,div_mul_cancel₀ _ dp.ne']
  have yl:-a/4≤y:=by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ dp
    nlinarith only [fund,debit,mul_nonneg hp.le bp.le,mul_pos ap hp]
  have yu:y≤2*a:=by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ dp
    nlinarith only [fund,credit,mul_le_mul_of_nonneg_left small hp.le,mul_le_mul_of_nonneg_right ha ap.le,
      mul_nonneg hp.le bp.le,sq_nonneg a]
  obtain ⟨d,dr,du,eq,lift,close,price⟩ := reserveAt sp ap qp bp quarter unit actual size old square slack yl yu X small
  exact ⟨y,d,by linarith only [yl,ap],by linarith only [yu,ap],dr,du,eq,by nlinarith only [fund],lift,close,price⟩

end
end LogisticRenewal.MixedPilot
