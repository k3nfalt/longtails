import LongTails.Proofs.SeparableLogisticRelay.AdjustableEntrance
import LongTails.Proofs.SeparableLogisticRelay.AdjustablePriorRisk
import LongTails.Proofs.SeparableLogisticRelay.AdjustableParameters
namespace LogisticUniformCollision.Adjustable
open Param Replay Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma selected_history {H c B A k e:ℝ} {m:ℕ} (ap:10^8≤A) (room:10^6*A≤c) (hp:100≤H) (b:10000≤B) (bmax:B≤H^3) (duration:c≤H^2)
    (k0:k∈Icc (5/4:ℝ) (13/10)) (small:e≤1/10)
    (dur:(m:ℝ)≤total (periods c A)) (match':(m:ℝ)+1+(1-k)*total (periods c A)-k/6=e)
    (heat:2000*log H≤B*(A/c)) {x:ℝ} (choose:input B c A k x∈Icc (0:ℝ) 1):
    let f:=axes c k (width c A x);let _t:=measure B c A k x;let _M:=total (periods c A)
    ∀z<length c A m,∃i,margin (orbit B f Physical.zero z) f i≤0:=by
  intro f t M
  have cp:0<c:=by linarith only [ap,room]
  have bp:0<B:=by linarith only [b]
  have lp:1≤log H:=(le_log_iff_exp_le (by linarith only [hp])).mpr (by linarith only [exp_one_lt_three,hp])
  obtain ⟨dp,du,cd,lo,hi⟩:=interval ap room x
  obtain ⟨C,sl,su,sd,K,G⟩:=body k0 dp du cd
  have sp:0≤f.s:=(show 0≤1/c by positivity).trans sl
  have limit:1000*log H≤B*f.δ:=by
    change _≤B*width c A x
    have e:A/c=2*(A/(2*c)):=by ring
    rw [e] at heat;nlinarith only [heat,mul_le_mul_of_nonneg_left lo bp.le]
  have high:1000≤B*f.δ:=by linarith only [lp,limit]
  obtain ⟨t1,t2⟩:=read b choose
  have tg:|t-1/6|≤5/B:=t1.trans (div_le_div_of_nonneg_right (by norm_num) bp.le)
  have id:pulse c k M (width c A x)=M*drift f-f.b/8:=by dsimp only [f,pulse,drift,axes,Frame.K,Frame.b];ring
  have at':t=sigmoid (-(B*(M*drift f-f.b/8))):=by change sigmoid (-(B*pulse c k M (width c A x)))=_;rw [id]
  change t∈Icc (1/8:ℝ) (1/4) at t2
  have tap:=tap_magnitude bp (by linarith only [high] : 10≤B*f.δ) (at' ▸ t2)
  obtain ⟨_,_,_,steps⟩:=phase_size ap room
  obtain ⟨_,cap,_,_,_,_,_,_⟩:=bounds ap room
  exact prior hp (by linarith only [b]) bmax (steps.trans duration) (dur.trans (by linarith only [cap,duration,cp]))
    (show f.θ=3/4 from rfl) k0 dp du sp limit high t2 tg small match' tap at' G
end LogisticUniformCollision.Adjustable
