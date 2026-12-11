import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmPulse
namespace LogisticUniformCollision.HighWarm
open Real Set Replay
lemma axis (f:Frame) (w:State):w.lam=tilt f w-w.second f:=by dsimp only [tilt,State.second,Frame.a];ring
lemma vertical (f:Frame) (w:State):w.E=f.a*tilt f w+f.δ*w.second f:=by linarith only [read_tilt f w]
lemma third_scores (f : Frame) (w : State) :
    w.third f = w.h - (f.θ+f.k)*w.first - f.k*w.second f := by
  dsimp only [State.third, State.first, State.second, Frame.a, Frame.b, Frame.K]
  ring

lemma third_from_caps (f : Frame) (w : State) {x y : ℝ} (hθ : 0 ≤ f.θ+f.k) (hk : 0 ≤ f.k)
    (hx : w.first ≤ x) (hy : w.second f ≤ y) :
    w.h-(f.θ+f.k)*x-f.k*y ≤ w.third f := by
  rw [third_scores]
  linarith only [mul_le_mul_of_nonneg_left hx hθ, mul_le_mul_of_nonneg_left hy hk]

lemma gates_of_band {B ν:ℝ} {f:Frame} {w:State} (θ:f.θ=3/4) (k:f.k∈Icc (5/4:ℝ) (13/10)) (d:f.δ∈Icc (0:ℝ) (1/10^6))
    (b:0≤B) (small:exp (-(B*(f.δ/4)))≤ν)
    (neg:tilt f w∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ))
    (rd:|w.second f|≤f.δ/100) (h:0≤w.h):
    1-ν≤weights B f w 0 ∧ weights B f w 2≤ν ∧ |w.lam|≤3*f.δ ∧ |w.E|≤3*f.δ:=by
  have ax:=axis f w;have vz:=vertical f w
  have dd:=d.1;have up:=d.2
  have aa:f.a∈Icc (999/1000:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith
  have az:=aa.1;have au:=aa.2
  have l:w.lam∈Icc (-(3:ℝ)*f.δ) (-(7/10)*f.δ):=⟨by linarith only [ax,neg.1,(abs_le.mp rd).2,dd],by linarith only [ax,neg.2,(abs_le.mp rd).1,dd]⟩
  have ez:w.E∈Icc (-(3:ℝ)*f.δ) (-(7/10)*f.δ):=by
    have v:=mul_le_mul_of_nonneg_left neg.2 (by linarith only [az] : 0≤f.a)
    have vv:=mul_le_mul_of_nonneg_left neg.1 (by linarith only [az] : 0≤f.a)
    have dz:=mul_le_mul_of_nonneg_left (abs_le.mp rd).2 dd
    have dz':=mul_le_mul_of_nonneg_left (abs_le.mp rd).1 dd
    have sq:=mul_le_mul_of_nonneg_left up dd
    constructor <;> nlinarith only [vz,v,vv,dz,dz',sq,dd,mul_le_mul_of_nonneg_right az dd,mul_le_mul_of_nonneg_right au dd]
  have one:w.first≤ -(f.δ/4):=by dsimp only [State.first];linarith only [l.2,ez.2,dd]
  have third:f.δ/4≤w.third f:=by
    have lower := third_from_caps f w (by linarith only [θ,k.1]) (by linarith only [k.1])
      one (abs_le.mp rd).2
    rw [θ] at lower
    nlinarith only [lower,h,mul_le_mul_of_nonneg_right k.1 dd,dd]
  have A:=Replay.binary (y:=(1:ℝ)) (m:=f.δ/4) (t:=w.first) b (Or.inr ⟨rfl,one⟩)
  have C:=Replay.binary (y:=(0:ℝ)) (m:=f.δ/4) (t:=w.third f) b (Or.inl ⟨rfl,third⟩)
  refine ⟨?_,?_,abs_le.mpr ⟨by linarith only [l.1],by linarith only [l.2,dd]⟩,abs_le.mpr ⟨by linarith only [ez.1],by linarith only [ez.2,dd]⟩⟩
  · change 1-ν≤sigmoid (-(B*w.first));linarith only [(abs_le.mp (A.trans small)).1]
  · change sigmoid (-(B*w.third f))≤ν;linarith only [(abs_le.mp (C.trans small)).2]
lemma heat_score {f:Frame} {w:State} {B ν:ℝ} (a:f.a∈Icc (0:ℝ) 1) (d:|f.a*f.θ-f.δ*f.k|≤1)
    (off:1-ν≤weights B f w 0) (zero:weights B f w 2≤ν):
    |(realStep B f w).second f-(w.second f-f.a+weights B f w 1)|≤2*ν:=by
  let q:=weights B f w
  have e:(realStep B f w).second f-(w.second f-f.a+q 1)=f.a*(1-q 0)+(f.a*f.θ-f.δ*f.k)*q 2:=by
    change (w.add f (q 0) (q 1) (q 2)).second f-(w.second f-f.a+q 1)=_
    dsimp only [State.add,State.second,Frame.a];ring
  change |(realStep B f w).second f-(w.second f-f.a+q 1)|≤2*ν
  have pos (j:Fin 3):q j∈Icc (0:ℝ) 1:=Reset.probabilities B f w j
  change 1-ν≤q 0 at off;change q 2≤ν at zero
  have lo:|1-q 0|≤ν:=by rw [abs_of_nonneg (by linarith only [(pos 0).2])];linarith only [off]
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a.1,abs_of_nonneg (pos 2).1]
  nlinarith only [mul_le_mul a.2 lo (abs_nonneg _) zero_le_one,mul_le_mul d zero (pos 2).1 zero_le_one]
lemma gates {B ν:ℝ} {f:Frame} {w:State} (θ:f.θ=3/4) (k:f.k=129/100) (d:f.δ∈Icc (0:ℝ) (1/10^6))
    (b:0≤B) (small:exp (-(B*(f.δ/4)))≤ν)
    (neg:tilt f w∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ))
    (rd:|w.second f|≤f.δ/100) (h:0≤w.h):
    1-ν≤weights B f w 0 ∧ weights B f w 2≤ν ∧ |w.lam|≤3*f.δ ∧ |w.E|≤3*f.δ :=
  gates_of_band θ (by rw [k]; norm_num) d b small neg rd h

end LogisticUniformCollision.HighWarm
