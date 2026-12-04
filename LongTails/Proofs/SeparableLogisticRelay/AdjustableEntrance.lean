import LongTails.Proofs.SeparableLogisticRelay.AdjustablePhysical
import LongTails.Proofs.SeparableLogisticRelay.AdjustableParameters
namespace LogisticUniformCollision.Adjustable
open Param Replay Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
noncomputable def length (c A:ℝ) (m:ℕ):ℕ:=1+(11*periods c A+6)+2+m
lemma selected {H c B A k e:ℝ} {m:ℕ} (ap:10^8≤A) (room:10^6*A≤c) (hp:100≤H) (b:10000≤B) (bmax:B≤H^3) (duration:c≤H^2)
    (k0:k∈Icc (5/4:ℝ) (13/10)) (small:e≤1/10)
    (dur:(m:ℝ)≤total (periods c A)) (match':(m:ℝ)+1+(1-k)*total (periods c A)-k/6=e)
    (heat:2000*log H≤B*(A/c)) {x:ℝ} (choose:input B c A k x∈Icc (0:ℝ) 1):
    let f:=axes c k (width c A x);let t:=measure B c A k x;let M:=total (periods c A)
    let w:=orbit B f Physical.zero (length c A m)
    |B*w.lam-(3-6*input B c A k x)|≤1/100 ∧ |B*w.E-(B*f.δ)*e|≤1/50 ∧ |w.h-f.s*(M+t)|≤15/(1000*B):=by
  intro f t M w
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
  have run:=reach hp (by linarith only [b]) bmax (steps.trans duration) (dur.trans (by linarith only [cap,duration,cp]))
    (show f.θ=3/4 from rfl) k0 dp du sp limit high t2 tg small match' tap at' G
  have aa:0≤f.a:=by linarith only [C.aa.1]
  have bb:|f.b|≤1:=abs_le.mpr ⟨by linarith only [C.bb.1],by linarith only [C.bb.2]⟩
  have s:=calibrated_read bp k0 aa bb K dp.le du tg match' run
  have tr:B*(1/8-3/4*t)=3-6*input B c A k x:=by dsimp only [input,t];ring
  exact ⟨tr ▸ s.1,s.2⟩
lemma entrance_span {c A k B:ℝ} {m:ℕ} (ap:10^8≤A) (room:10^6*A≤c) (b:10000≤B) (k0:k∈Icc (5/4:ℝ) (13/10))
    (O:ℝ→Prop)
    (passing:∀x,input B c A k x∈Icc (0:ℝ) 1→O x ∧
      |B*(orbit B (axes c k (width c A x)) Physical.zero (length c A m)).lam-(3-6*input B c A k x)|≤1/100):
    span (fun x=>(B*(orbit B (axes c k (width c A x)) Physical.zero (length c A m)).lam+1)/2) O:=by
  let f:=fun x=>axes c k (width c A x)
  have cont:=iter f (cf ap room) B (fun _=>Physical.zero) ⟨continuous_const,continuous_const,continuous_const⟩ (length c A m)
  apply transfer (take b ap room k0) ((continuous_const.mul cont.1).add continuous_const |>.div_const _)
  · exact fun x _ sel=>(passing x sel).1
  · right;intro x _
    constructor
    · intro eq;have s:=(passing x (by rw [eq];norm_num)).2;rw [eq] at s
      change 1≤(B*(orbit B (axes c k (width c A x)) Physical.zero (length c A m)).lam+1)/2
      linarith only [(abs_le.mp s).1]
    · intro eq;have s:=(passing x (by rw [eq];norm_num)).2;rw [eq] at s
      change (B*(orbit B (axes c k (width c A x)) Physical.zero (length c A m)).lam+1)/2≤0
      linarith only [(abs_le.mp s).2]
end LogisticUniformCollision.Adjustable
