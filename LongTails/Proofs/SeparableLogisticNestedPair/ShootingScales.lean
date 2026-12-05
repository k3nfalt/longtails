import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalError
import LongTails.Proofs.SeparableLogisticNestedPair.PivotFeedback

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticMixedPivots (lower)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
variable {K P : ℕ} {τ : ℝ}
noncomputable section

structure Scales (δ r N c τ : ℝ) (P K : ℕ) : Prop where
  core : Scale δ r (N/2)
  time : Timing δ τ P K
  size : 100≤N
  cap : 1000≤c
  separated : 11000≤c*δ
  dose : 32768*N≤c^3*lower δ P
  small : 16*(1/c^7)≤τ
  cross : 80≤τ*c*N

variable {δ r N c : ℝ}

abbrev Controls (K P : ℕ) (τ c : ℝ) := Cube K P (sweepLength c) τ (1/c^7)

lemma min_weight (S : Scales δ r N c τ P K) (x : Controls K P τ c) :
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
  have v0 : 1/(4*N)≤v := (source S.size x).1
  have tot := mul_le_mul kv v0 (by positivity) pc.1.le
  have lb := mul_le_mul_of_nonneg_right tot lm
  change 1/c^4≤(k*v)*lower δ P/8192
  apply le_trans _ (div_le_div_of_nonneg_right lb (by norm_num : (0:ℝ)≤8192))
  field_simp
  nlinarith only [S.dose]

lemma tuned (S : Scales δ r N c τ P K) (x : Controls K P τ c) :
    (physical δ r N c x).Windows τ (1/c^7) := by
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
  have d:=min_weight S x
  have lowerH : 65536*(1/c^7)≤w.b*lower δ P := by
    have u : 65536*(1/c^7) ≤ 8192*(1/c^4) := by
      field_simp
      have p : 8≤c^3 := (by linarith only [S.cap] : 8≤c).trans (by simpa using pow_le_pow_right₀ (by linarith only [S.cap] : 1≤c) (show 1≤3 by decide))
      nlinarith only [p]
    linarith only [d,u]
  have length := lengthWindow S.cap pc.1 ⟨pc.2.2.1,pc.2.2.2.1⟩
  refine ⟨S.core,S.time,gateFit x S.time.noise.le,pc.1,?_,bpos,bd,hh,?_,by positivity,lowerH,length.2⟩
  · change k≤1/10
    have kk : k≤δ/200 := pc.2.1
    linarith only [kk,S.core.tiny]
  · change k*(-2+25*v/8)= -2*k+25*(k*v)/8
    ring

lemma slope_room (S : Scales δ r N c τ P K) (x : Controls K P τ c) :
    let w:=physical δ r N c x
    20*w.b≤τ ∧ 1/2≤1-w.Kx*(slope N x)^2 := by
  intro w
  have cp : 0<c := by linarith only [S.cap]
  have np : 0<N := by linarith only [S.size]
  have src:=source S.size x
  have Q := (gateFit x S.time.noise.le).core
  have bounds := FiveGram.bounds S.core Q.1 Q.2.1 src.2.2.1.le src.2.2.2.1 (by linarith only [S.separated] : 1000≤c*δ)
  have ku : w.Kx≤4/c := bounds.2.1
  have b := mul_le_mul ku src.2.1 src.2.2.1.le (by positivity)
  have ub : 20*((4/c)*(1/N))≤τ := by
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
