import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalError
import LongTails.Proofs.SeparableLogisticNestedPair.PivotFeedback

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticMixedPivots (lower)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
variable {K P : ℕ} {τ : ℝ}
noncomputable section
variable {Q : ℝ}

structure Scales (δ r N c τ Q : ℝ) (P K : ℕ) : Prop where
  core : Scale δ r (N/2)
  time : Timing δ τ P K
  size : 100≤N
  cap : 1000≤c
  separated : 11000≤c*δ
  dose : 32768*N≤c^3*lower δ P
  resolution : 64*c^2≤Q
  paid : 10^110*c^2≤Q*lower δ P
  small : 16*(1/Q)≤τ
  cross : 80*(BurnScale.factor N:ℝ)≤τ*c*N
  depth : 2≤(P:ℝ)*δ

variable {δ r N c : ℝ}

abbrev Controls (K P : ℕ) (τ c Q : ℝ) := Cube K P (sweepLength c) τ (1/Q)

lemma min_weight (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    let w := physical δ r N c x
    1/c^4 ≤ w.b*lower δ P/8192 := by
  intro w
  let k:=priceScale δ r N c x
  let v:=slope N x
  have pc:=physicalPrice S.core S.size S.separated S.time.noise.le x
  have cp : 0<c := by linarith only [S.cap]
  have np : 0<N := by linarith only [S.size]
  have lm : 0≤lower δ P := by dsimp [lower];positivity [S.core.pos]
  have kv : 1/c≤k := (div_le_iff₀ cp).mpr (by linarith only [pc.2.2.1,mul_comm c k] : 1≤k*c)
  have v0 : 1/(4*N)≤v := (div_le_div_of_nonneg_right (BurnScale.bounds S.size).1 (by positivity)).trans (source S.size x).1
  have tot := mul_le_mul kv v0 (by positivity) pc.1.le
  have lb := mul_le_mul_of_nonneg_right tot lm
  change 1/c^4≤(k*v)*lower δ P/8192
  apply le_trans _ (div_le_div_of_nonneg_right lb (by norm_num : (0:ℝ)≤8192))
  field_simp
  nlinarith only [S.dose]

lemma Scales.large (S : Scales δ r N c τ Q P K) : 4≤Q := by
  nlinarith only [S.cap,S.resolution,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1000) S.cap]

lemma Scales.duration (S : Scales δ r N c τ Q P K) : c^4≤Q^2 := by
  have h:c^2≤Q:=by linarith only [S.resolution,sq_nonneg c]
  simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg c) h 2

lemma heat_gain (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    let w:=physical δ r N c x
    64/Q≤w.b*(w.b*lower δ P/8192) := by
  intro w
  have cp:0<c:=by linarith only [S.cap]
  have np:0<N:=by linarith only [S.size]
  have qp:0<Q:=by linarith only [S.large]
  have pc:=physicalPrice S.core S.size S.separated S.time.noise.le x
  have kl:1/c≤w.Kx:=(div_le_iff₀ cp).mpr (by change 1≤priceScale δ r N c x*c;linarith only [pc.2.2.1])
  have v:=source S.size x
  have q:= (BurnScale.bounds S.size).2.1
  have vs:1/(8*10^50)≤slope N x:=by
    apply le_trans _ v.1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [q]
  have lo:1/(8*10^50*c)≤w.b:=by
    rw [show 1/(8*10^50*c)=(1/c)*(1/(8*10^50)) by ring]
    exact mul_le_mul kl vs (by positivity) pc.1.le
  have m0 : 0≤lower δ P:=by dsimp only [lower];positivity [S.core.pos]
  have e:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo 2) m0
  have lb : 64/Q≤(1/(8*10^50*c))^2*lower δ P/8192 := by
    field_simp
    nlinarith only [S.paid,sq_nonneg c]
  nlinarith only [e,lb]

lemma heat_weight (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    let w:=physical δ r N c x
    64/Q≤w.b*lower δ P/8192 := by
  intro w
  have pc:=physicalPrice S.core S.size S.separated S.time.noise.le x
  have src:=source S.size x
  have b0:0≤w.b:=mul_nonneg pc.1.le src.2.2.1.le
  have k1:w.Kx≤1:=by have z:w.Kx≤δ/200:=pc.2.1;linarith only [z,S.core.tiny]
  have b1:w.b≤1:= (mul_le_mul_of_nonneg_left (src.2.2.2.1.trans (by norm_num) : slope N x≤1) pc.1.le).trans (by change (physical δ r N c x).Kx*1≤1;simpa only [mul_one] using k1)
  have m0:0≤lower δ P:=by dsimp only [lower];positivity [S.core.pos]
  have a:=heat_gain S x
  exact a.trans (mul_le_of_le_one_left (by positivity) b1)

lemma unit_weight (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    let w:=physical δ r N c x
    1/Q≤w.b*lower δ P/8192 :=
  (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤64) (by linarith only [S.large])).trans (heat_weight S x)

lemma Scales.temperature (S : Scales δ r N c τ Q P K) {B:ℝ} (hot : ThermalResolution.heat Q≤B) (T:ℝ) (len:T≤c^4) :
    T*5*Real.exp (-(B*(1/Q)))≤1/(10*B) := ThermalResolution.tail (by linarith only [S.large]) hot (len.trans S.duration)

lemma Scales.hot (S : Scales δ r N c τ Q P K) {B:ℝ} (hot : ThermalResolution.heat Q≤B) : Q≤B :=
  ThermalResolution.above (by linarith only [S.large]) hot

lemma Scales.drift (S : Scales δ r N c τ Q P K) {B:ℝ} (hot : ThermalResolution.heat Q≤B) : 1/(10*B)≤1/Q :=
  one_div_le_one_div_of_le (by linarith only [S.large]) (by linarith only [S.hot hot,S.large])

lemma tuned (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    (physical δ r N c x).Windows τ (1/Q) := by
  let w:=physical δ r N c x
  let k:=priceScale δ r N c x
  let v:=slope N x
  have pc:=physicalPrice S.core S.size S.separated S.time.noise.le x
  have src:=source S.size x
  have cp : 0<c := by linarith only [S.cap]
  have np : 0<N := by linarith only [S.size]
  have bpos : 0<k*v := mul_pos pc.1 src.2.2.1
  have bd : 100*(k*v)≤k := by nlinarith only [mul_le_mul_of_nonneg_left src.2.2.2.1 pc.1.le]
  have diff : |launch x true-launch x false|≤1 := abs_le.mpr
    ⟨by linarith only [(launch_range x true).1,(launch_range x false).2],
     by linarith only [(launch_range x true).2,(launch_range x false).1]⟩
  have hh : |k*v*(launch x true-launch x false)/N| ≤ k*v := by
    rw [abs_div,abs_mul,abs_of_pos np,abs_of_pos bpos,div_le_iff₀ np]
    nlinarith only [mul_le_mul_of_nonneg_left diff bpos.le,mul_le_mul_of_nonneg_left S.size bpos.le,bpos]
  have d : 64/Q≤w.b*lower δ P/8192:=heat_weight S x
  have lowerH : 65536*(1/Q)≤w.b*lower δ P := by
    rw [show (64:ℝ)/Q=64*(1/Q) by ring] at d
    linarith only [d,one_div_nonneg.mpr (by linarith only [S.large] : 0≤Q)]
  have Qpos:0<Q:=by linarith only [S.large]
  have length := lengthWindow S.cap pc.1 ⟨pc.2.2.1,pc.2.2.2.1⟩
  refine ⟨S.core,S.time,gateFit x S.time.noise.le,pc.1,?_,bpos,bd,hh,?_,by positivity,lowerH,length.2⟩
  · change k≤1/10
    have kk : k≤δ/200 := pc.2.1
    linarith only [kk,S.core.tiny]
  · change k*(-2+25*v/8)= -2*k+25*(k*v)/8
    ring

lemma slope_room (S : Scales δ r N c τ Q P K) (x : Controls K P τ c Q) :
    let w:=physical δ r N c x
    20*w.b≤τ ∧ 1/2≤1-w.Kx*(slope N x)^2 := by
  intro w
  have cp : 0<c := by linarith only [S.cap]
  have np : 0<N := by linarith only [S.size]
  have src:=source S.size x
  have box := (gateFit x S.time.noise.le).core
  have bounds := FiveGram.bounds S.core box.1 box.2.1 src.2.2.1.le src.2.2.2.1 (by linarith only [S.separated] : 1000≤c*δ)
  have ku : w.Kx≤4/c := bounds.2.1
  have b := mul_le_mul ku src.2.1 src.2.2.1.le (by positivity)
  have ub : 20*((4/c)*((BurnScale.factor N:ℝ)/N))≤τ := by
    field_simp
    nlinarith only [S.cross]
  have uk : w.Kx≤1/2 := bounds.2.2.2.2.1
  have l : 0≤w.Kx := bounds.2.2.1.le
  have v2 : (slope N x)^2≤1 := pow_le_one₀ src.2.2.1.le (by linarith only [src.2.2.2.1])
  constructor
  · change 20*(w.Kx*slope N x)≤τ
    linarith only [ub,b]
  · linarith only [mul_le_mul_of_nonneg_left v2 l,uk]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
