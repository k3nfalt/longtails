import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxLanding
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable HighWarm
lemma initial_level {f:Frame} {w:State} {M t E B:ℝ} {m:ℕ} (kr:f.k∈Icc (5/4:ℝ) (13/10)) (θ:f.θ=3/4)
    (d:f.δ∈Ioc (0:ℝ) (1/10^6)) (_sp:0≤f.s) (_mp:0≤M) (heat:1000≤B*f.δ)
    (selected:t-1/6∈Icc f.δ (3*f.δ/2)) (er:E∈Icc (-(95/100):ℝ) (-(93/100)))
    (match':(m:ℝ)+1+(1-f.k)*M-f.k/6=E) (read:same f (1/(1000*B)) w (attained M f.k f.s f.δ t m)):
    |tilt f w-f.δ*E|≤f.δ/1000 ∧ |w.h-f.s*(M+t)|≤15/(1000*B) ∧
    (t-1/6=f.δ → w.second f≤ -(f.δ/10)) ∧ (t-1/6=3*f.δ/2 → f.δ/10≤w.second f):=by
  have bp:0<B:=pos_of_mul_pos_left (by linarith only [heat] : 0<B*f.δ) d.1.le
  have small:1/(1000*B)≤f.δ/1000000:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [heat])
  have a:0≤f.a:=by dsimp only [Frame.a];linarith only [d.2]
  have b:|f.b|≤1:=by dsimp only [Frame.b];rw [θ,abs_le];constructor <;> nlinarith only [d.1,mul_le_mul kr.2 d.2 d.1.le (by norm_num),mul_nonneg (by linarith only [kr.1] : 0≤f.k) d.1.le]
  have K:|f.K|≤4:=by dsimp only [Frame.K];rw [θ,abs_le];constructor <;> linarith only [kr.1,kr.2]
  obtain ⟨l',e',h'⟩:=readout read (by positivity) a b K
  let x:=t-1/6
  have l:|w.lam+3/4*x|≤2*(1/(1000*B)):=by
    change |w.lam-(1/8-3/4*t)|≤_ at l'
    convert l' using 1;dsimp only [x];ring_nf
  have et:|w.E-f.δ*(E-f.k*x)|≤3*(1/(1000*B)):=by
    have id:(attained M f.k f.s f.δ t m).E=f.δ*(E-f.k*x):=by dsimp only [attained,x];linear_combination f.δ*match'
    rwa [id] at e'
  have loc:x∈Icc f.δ (3*f.δ/2):=selected
  have xl:|w.lam|≤2*f.δ:=by
    rw [abs_le];constructor <;> linarith only [(abs_le.mp l).1,(abs_le.mp l).2,small,loc.1,loc.2,d.1]
  have kxx:|f.k*x|≤2*f.δ:=by
    rw [abs_mul,abs_of_nonneg (by linarith only [kr.1]:0≤f.k),abs_of_nonneg (d.1.le.trans loc.1)]
    nlinarith only [mul_le_mul kr.2 loc.2 (d.1.le.trans loc.1) (by norm_num),d.1]
  have tilt':|tilt f w-f.δ*E|≤f.δ/1000:=by
    have id:tilt f w-f.δ*E=(w.E-f.δ*(E-f.k*x))+f.δ*(w.lam-f.k*x):=by dsimp only [tilt];ring
    rw [id];apply (abs_add_le ..).trans;rw [abs_mul,abs_of_pos d.1]
    have sub:|w.lam-f.k*x|≤4*f.δ:=(abs_sub ..).trans (by linarith only [xl,kxx])
    nlinarith only [mul_le_mul_of_nonneg_left sub d.1.le,mul_le_mul_of_nonneg_left d.2 d.1.le,et,small,d.1]
  refine ⟨tilt',?_,?_,?_⟩
  · change |w.h-f.s*(M+t)|≤15*(1/(1000*B)) at h';simpa [div_eq_mul_inv] using h'
  · intro edge;change x=f.δ at edge;rw [edge] at l
    nlinarith only [axis f w,(abs_le.mp l).1,(abs_le.mp tilt').2,small,mul_le_mul_of_nonneg_left er.2 d.1.le,d.1]
  · intro edge;change x=3*f.δ/2 at edge;rw [edge] at l
    nlinarith only [axis f w,(abs_le.mp l).2,(abs_le.mp tilt').1,small,mul_le_mul_of_nonneg_left er.1 d.1.le,d.1]
end LogisticUniformCollision.HighBox
