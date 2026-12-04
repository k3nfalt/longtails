import LongTails.Proofs.SeparableLogisticRelay.RelayLaunchPivot
import LongTails.Proofs.SeparableLogisticRelay.AdjustableFour
import LongTails.Proofs.SeparableLogisticRelay.RelayFiniteStrip
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
namespace LogisticUniformCollision.Balanced
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma select_adjustable_reset {B r A ν:ℝ} (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (ok:ℝ→Prop) (init:span (fun x=>(u (f x) (w x) B+r)/(2*r)) ok)
    (b:10^50≤B) (rr:0<r) (tiny:r≤B/1000) (r0:2*(1+Real.log A)≤r)
    (large:∀x,ok x→10^6≤U (f x) (w x) B) (cap:∀x,ok x→U (f x) (w x) B≤A)
    (co:∀x,ok x→Coeff (f x)) (θ:∀x,ok x→(f x).θ∈Icc (74/100:ℝ) (3/4))
    (replay:∀x,ok x→|u (f x) (w x) B|≤r→weights B (f x) (w x) 1∈Icc (18/100:ℝ) (32/100)→AdjustableReset.Return B (f x) (w x) ν):
    let p:=fun x=>orbit B (f x) (w x) 4
    span (fun x=>(u (f x) (p x) B+1)/2) (fun x=>
      (ok x ∧ |u (f x) (w x) B|≤r) ∧ weights B (f x) (w x) 1∈Icc (18/100:ℝ) (32/100) ∧ AdjustableReset.Return B (f x) (w x) ν):=by
  intro p
  let Y:=fun x=>u (f x) (w x) B
  let Z:=fun x=>weights B (f x) (w x) 1
  let T:=fun x=>(Z x-18/100)/(14/100)
  have pr:0<2*r:=by positivity
  have bp:0<B:=by linarith only [b]
  have cont:Continuous Z:=by
    obtain ⟨l,e,h⟩:=CW
    obtain ⟨d,t,k,s⟩:=CF
    change Continuous (fun x=>Real.sigmoid (-(B*(-(f x).a*(w x).lam+(w x).E))))
    dsimp only [Frame.a];fun_prop
  let O:=fun x=>ok x ∧ |Y x|≤r
  have chart:span T O:=by
    apply transfer init (show Continuous T from (cont.sub continuous_const).div_const _)
    · intro x o v;refine ⟨o,?_⟩;apply abs_le.mpr
      exact ⟨by linarith only [(le_div_iff₀ pr).mp v.1],by linarith only [(div_le_iff₀ pr).mp v.2]⟩
    · left;intro x o
      obtain ⟨lo,hi,_⟩:=launch_pivot (co x o).aa.1 (large x o) (cap x o) r0
      constructor
      · intro z;have eq:Y x= -r:=by dsimp only [Y];linarith only [(div_eq_iff pr.ne').mp z]
        dsimp only [T,Z];linarith only [lo eq]
      · intro z;have eq:Y x=r:=by dsimp only [Y];linarith only [(div_eq_iff pr.ne').mp z]
        dsimp only [T,Z];linarith only [hi eq]
  have decode (x:ℝ) (val:T x∈Icc (0:ℝ) 1):Z x∈Icc (18/100:ℝ) (32/100):=by
    dsimp only [T] at val
    exact ⟨by linarith only [val.1],by linarith only [val.2]⟩
  have cc:Continuous (fun x=>(u (f x) (p x) B+1)/2):=((continuous_const.mul (iter f CF B w CW 4).1).add continuous_const).div_const _
  apply transfer chart cc
  · intro x o v;have z:=decode x v;exact ⟨o,z,replay x o.1 o.2 z⟩
  · right;intro x o
    have lam:|(w x).lam|≤1/1000:=by
      have hz:=o.2
      change |B*(w x).lam|≤r at hz
      rw [abs_mul,abs_of_pos bp] at hz
      apply (mul_le_mul_iff_right₀ bp).mp;nlinarith only [hz,tiny]
    constructor
    · intro z
      have eq:Z x=18/100:=by dsimp only [T] at z;linarith only [z]
      have result:=replay x o.1 o.2 (by change Z x∈Icc _ _;rw [eq];norm_num)
      have d:=result.balance
      change |(p x).lam-((w x).lam+1-Z x-(f x).θ)|≤12*Reset.ε₀ at d
      have lo:(1/100:ℝ)≤(p x).lam:=by dsimp only [Reset.ε₀] at d;linarith only [(abs_le.mp d).1,(abs_le.mp lam).1,(θ x o.1).2,eq]
      change 1≤(B*(p x).lam+1)/2;nlinarith only [mul_le_mul_of_nonneg_left lo bp.le,b]
    · intro z
      have eq:Z x=32/100:=by dsimp only [T] at z;linarith only [z]
      have result:=replay x o.1 o.2 (by change Z x∈Icc _ _;rw [eq];norm_num)
      have d:=result.balance
      change |(p x).lam-((w x).lam+1-Z x-(f x).θ)|≤12*Reset.ε₀ at d
      have hi:(p x).lam≤ -(1/100:ℝ):=by dsimp only [Reset.ε₀] at d;linarith only [(abs_le.mp d).2,(abs_le.mp lam).2,(θ x o.1).1,eq]
      change (B*(p x).lam+1)/2≤0;nlinarith only [mul_le_mul_of_nonneg_left hi bp.le,b]
end LogisticUniformCollision.Balanced
