import LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarWitness

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger
noncomputable section
open CalendarTrace CalendarLaunch LogisticRenewal.Motif LogisticRenewal.Period.Empirical
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq I] in
lemma bias (A:Trace I E) {V w K r v B:ℝ} (shape:Shape A V w K (1/8) 1)
    (v1:1≤V) (vw:V≤w) (k1:1≤K) (rr:1≤r) (vp:1≤v) (bp:0<B) (log:Real.log (1+B)≤r):
    ∃z:E,Reads A z (fun i=>odds B (r*A.dose i)-(v*r)*A.threshold i) ∧
      ⟪z,A.axis⟫=0 ∧ ‖z‖≤2*(v*r)*K^2*w:=by
  have Vp:=zero_lt_one.trans_le v1
  have wp:=Vp.trans_le vw
  have kp:=zero_lt_one.trans_le k1
  have rp:=zero_lt_one.trans_le rr
  have vv:=zero_lt_one.trans_le vp
  have vr:=mul_pos vv rp
  let x(i:I):=odds B (r*A.dose i)-(v*r)*A.threshold i
  let H:=r+(v*r)*(K*(w/V))
  have xbound(i:I):|x i|≤H:=by
    have l:=bounds bp (one_le_mul_of_one_le_of_one_le rr (shape.minDose i))
    have low:=mul_nonpos_of_nonneg_of_nonpos vr.le (shape.bias i).2
    have high:=mul_le_mul_of_nonneg_left (shape.bias i).1 vr.le
    dsimp only [x,H]
    rw [abs_of_nonneg (by linarith only [low,l.1])]
    nlinarith only [high,l.2,log]
  obtain ⟨z,read,ort,sz⟩:=shape.reads.interpolate x H (by dsimp only [H];positivity) xbound
  refine ⟨z,read,ort,sz.trans ?_⟩
  have sq:Real.sqrt V≤V:=by
    nlinarith only [Real.sq_sqrt Vp.le,Real.sqrt_nonneg V,mul_nonneg Vp.le (sub_nonneg.mpr v1),Vp.le]
  have wv:Real.sqrt V≤w:=sq.trans vw
  have first:K*Real.sqrt V*r≤(v*r)*K^2*w:=by
    calc
      _ ≤ K*w*r:=by gcongr
      _ ≤ (v*r)*K^2*w:=by
        have ineq:=one_le_mul_of_one_le_of_one_le vp k1
        nlinarith only [mul_le_mul_of_nonneg_right ineq (show 0≤K*w*r by positivity)]
  have second:K*Real.sqrt V*((v*r)*(K*(w/V)))≤(v*r)*K^2*w:=by
    apply le_trans (b:=K*V*((v*r)*(K*(w/V))))
    · gcongr
    · apply le_of_eq;field_simp
  dsimp only [H];linarith only [first,second,mul_add (K*Real.sqrt V) r ((v*r)*(K*(w/V)))]

lemma scalar {θ v Q K w r c b:ℝ} (vp:1≤v) (kp:1≤K) (wp:1≤w)
    (rp:2048≤r) (fund:65536*r*K^2*w≤θ) (payment:v*θ/2≤Q)
    (ck:c≤K) (bp:4≤b) :
    128≤Q ∧ c≤Q ∧ 2*(v*r)*K^2*w≤Q/64 ∧ (v*r)*(K*w)≤Q/64 ∧
    v*(r/K)≤Q/32 ∧ v*(r/K)*c≤Q/4*b :=by
  have kn:=zero_lt_one.trans_le kp
  have rn:0<r:=by linarith only [rp]
  have vn:=zero_lt_one.trans_le vp
  have rw1:1≤K^2*w:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ kp) wp
  have dollars:65536*(v*r)*K^2*w≤2*Q:=by nlinarith only [mul_le_mul_of_nonneg_left fund vn.le,payment]
  have base:v*r≤(v*r)*K^2*w:=by nlinarith only [mul_le_mul_of_nonneg_left rw1 (mul_pos vn rn).le]
  have vr:r≤v*r:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right vp rn.le
  have kw:K*w≤K^2*w:=by
    apply mul_le_mul_of_nonneg_right _ (zero_lt_one.trans_le wp).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr kp) kn.le]
  have scale:K≤K*w:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left wp kn.le
  have deep:K≤(v*r)*K^2*w:=by
    have one:1≤v*r:=by linarith only [vr,rp]
    nlinarith only [mul_le_mul_of_nonneg_right one (show 0≤K^2*w by positivity),scale,kw]
  have tiny:r/K≤r:=div_le_self rn.le kp
  have qpos:0≤Q:=by linarith only [dollars,base,vr,rp]
  have cmp:(r/K)*c≤r:=by
    calc
      _ ≤ (r/K)*K:=mul_le_mul_of_nonneg_left ck (div_nonneg rn.le kn.le)
      _ = _:=div_mul_cancel₀ _ kn.ne'
  exact ⟨by linarith only [dollars,base,vr,rp],by linarith only [dollars,deep,ck,kp],
    by linarith only [dollars,base,vr,rp],by nlinarith only [dollars,mul_le_mul_of_nonneg_left kw (mul_pos vn rn).le,base,vr,rp],
    by linarith only [dollars,base,vr,rp,mul_le_mul_of_nonneg_left tiny vn.le],
    by nlinarith only [dollars,base,mul_le_mul_of_nonneg_left cmp vn.le,mul_le_mul_of_nonneg_left bp qpos,vr,rp]⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger
