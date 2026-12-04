import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision.Warm
open Replay Set
lemma pulse_edges {B M y t v W a b d:ℝ} (bp:0≤B) (noise:Real.exp (-B/1000)≤1/1000)
    (t0:t∈Icc (1/8:ℝ) (7/8)) (model:v=Real.sigmoid (-(B*M)))
    (w:W∈Icc (187/1000:ℝ) (188/1000)) (aa:a∈Icc (99999/100000:ℝ) 1)
    (bb:b∈Icc (74999/100000:ℝ) (75001/100000)) (dd:d∈Icc (74999/100000:ℝ) (75001/100000))
    (E:|M-(W-b+d*t)|≤1/1000) (Y:|y-(2*a-1-t-d*v)|≤1/1000) :
    (t=14/100→8/100≤y) ∧ (t=37/100→y≤ -8/100) ∧
    (t=55/100→y≤ -8/100) ∧ (t=86/100→8/100≤y) :=by
  have v0:v∈Icc (0:ℝ) 1:=model ▸ ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩
  have d0:0≤d:=by linarith only [dd.1]
  have pos:=mul_nonneg d0 v0.1
  have ub:=mul_le_mul dd.2 v0.2 v0.1 (by norm_num : (0:ℝ)≤75001/100000)
  have nz:0≤t:=by linarith only [t0.1]
  have dtL:=mul_le_mul_of_nonneg_right dd.1 nz
  have dtU:=mul_le_mul_of_nonneg_right dd.2 nz
  have hotGate (z:t≤55/100):999/1000≤v:=by
    have m:M≤ -1/1000:=by linarith only [(abs_le.mp E).2,dtU,z,w.2,bb.1]
    rw [model];have h:=hot bp m;linarith only [h,noise]
  have hotCost (z:t≤55/100):74999/100000*(999/1000:ℝ)≤d*v:=
    mul_le_mul dd.1 (hotGate z) (by norm_num) d0
  have coolGate (z:86/100≤t):v≤1/1000:=by
    have m:1/1000≤M:=by linarith only [(abs_le.mp E).1,dtL,z,w.1,bb.2]
    rw [model];exact (cold bp m).trans noise
  refine ⟨?_,?_,?_,?_⟩
  · intro h;linarith only [(abs_le.mp Y).1,h,aa.1,ub]
  · intro h;have vc:=hotCost (by linarith only [h]);linarith only [(abs_le.mp Y).2,h,aa.2,vc]
  · intro h;have vc:=hotCost (by linarith only [h]);linarith only [(abs_le.mp Y).2,h,aa.2,vc]
  · intro h;have vc:=mul_le_mul dd.2 (coolGate h.ge) v0.1 (by norm_num : (0:ℝ)≤75001/100000)
    linarith only [(abs_le.mp Y).1,h,aa.1,vc]
end LogisticUniformCollision.Warm
