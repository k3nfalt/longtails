import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced
import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision.Balanced
open Replay Set
lemma ramp_gate {B U r α κ:ℝ} (up:1≤U) (big:100*U≤B) (rr:1≤r) (small:100*r≤B)
    (a:99/100≤α) (k:99/100≤κ):5*r≤B*(R U (-α*r)-R U (κ*r)):=by
  have u0:0<U:=by linarith only [up]
  have b:0<B:=by linarith only [up,big]
  have r0:0≤r:=by linarith only [rr]
  let d:=Real.exp (-α*r);let v:=Real.exp (κ*r)
  have e:0<Real.exp (α*r):=Real.exp_pos _
  have id:Real.exp (α*r)*d=1:=by dsimp only [d];rw [neg_mul,Real.exp_neg,mul_inv_cancel₀ e.ne']
  have dr:r*d≤2:=by
    have z:=Real.add_one_le_exp (α*r)
    have s:1+r/2≤Real.exp (α*r):=by nlinarith only [z,mul_le_mul_of_nonneg_right a r0,r0]
    nlinarith only [mul_le_mul_of_nonneg_right s (Real.exp_pos (-α*r)).le,id,Real.exp_pos (-α*r)]
  have dv:d≤1:=Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg (show 0≤α by linarith only [a]) r0])
  have vv:2≤v:=by
    have bound:9/10≤κ*r:=by nlinarith only [mul_le_mul_of_nonneg_right k r0,rr]
    have yy:=Real.add_one_le_exp (κ*r/2)
    have yz:(29/20:ℝ)≤Real.exp (κ*r/2):=by linarith only [yy,bound]
    dsimp only [v];rw [show κ*r=κ*r/2+κ*r/2 by ring,Real.exp_add]
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤29/20) yz]
  let D:=1+U*d;let V:=1+U*v
  have dp:0<D:=by dsimp only [D,d];positivity
  have vp:0<V:=by dsimp only [V,v];positivity
  have frac:3*(1/V)≤2*(1/D):=by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ vp dp];dsimp only [D,V]
    nlinarith only [up,mul_le_mul_of_nonneg_left dv u0.le,mul_le_mul_of_nonneg_left vv u0.le]
  have hot:15*r≤B*(1/D):=by
    rw [←mul_div_assoc,le_div_iff₀ dp]
    dsimp only [D];nlinarith only [small,big,mul_le_mul_of_nonneg_left dr u0.le,b]
  change 5*r≤B*(1/D-1/V)
  nlinarith only [hot,mul_le_mul_of_nonneg_left frac b.le]
lemma ramp {B r:ℝ} {f:Frame} {w:State} (A:Coeff f) (θ:f.θ∈Icc (0:ℝ) 1) (r0:1≤r)
    (up:1≤U f w B) (big:100*U f w B≤B) (small:100*r≤B) (no:B*weights B f w 2≤1):
    (u f w B=r→u f (realStep B f w) B≤ -2*r) ∧
      (u f w B= -r→2*r≤u f (realStep B f w) B):=by
  have b:0≤B:=by linarith only [up,big]
  have pp:=mul_nonneg b (Reset.probabilities B f w 2).1
  have lo:=mul_nonneg θ.1 pp;have hi:=mul_le_mul θ.2 no pp zero_le_one
  obtain ⟨x,y⟩:=pair f w B
  have eq:u f (realStep B f w) B=u f w B+B*(weights B f w 0-weights B f w 1)-f.θ*(B*weights B f w 2):=by dsimp [u,realStep,State.add];ring
  rw [eq,x,y]
  constructor
  · intro pos;rw [pos]
    have h:=ramp_gate up big r0 small A.aa.1 (by norm_num : (99/100:ℝ)≤1)
    rw [one_mul] at h;nlinarith only [h,lo,r0]
  · intro neg;rw [neg,neg_mul_neg]
    have h:=ramp_gate up big r0 small (by norm_num : (99/100:ℝ)≤1) A.aa.1
    rw [neg_one_mul] at h;nlinarith only [h,hi,r0]
end LogisticUniformCollision.Balanced
