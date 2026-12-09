import LongTails.Proofs.SeparableLogisticRelay.RelayBranch
import LongTails.Proofs.SeparableLogisticRelay.RelayGenericBranch
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmAlgebra
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmBand
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
namespace LogisticUniformCollision.Warm
open Replay Param Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma splice {B:ℝ} (f:ℝ→Frame) (w:ℝ→State) (F:ContinuousFrame f) (V:ContinuousState w) (ok:ℝ→Prop)
    (band:∀x,ok x→Corridor B (f x) (w x)) (S:span (fun x=>((w x).X (f x) B+8)/16) ok)
    (high:Bool):
    let l:ℝ:=if high then 55/100 else 14/100
    let h:ℝ:=if high then 86/100 else 37/100
    let u:=fun x=>orbit B (f x) (w x) 3
    span (fun x=>(B*(u x).lam+1)/2) (fun x=>(ok x ∧ |(w x).X (f x) B|≤8) ∧ r B (f x) (w x) 0 1∈Icc l h):=by
  intro l h u
  let X:=fun x=>(w x).X (f x) B
  let Y:=fun x=>B*(u x).lam
  have cX (v:ℝ→State) (sv:ContinuousState v): Continuous (fun x=>(v x).X (f x) B):=by
    rcases sv with ⟨la,e,h⟩;rcases F with ⟨d,t,k,s⟩;dsimp only [State.X,State.second,Frame.a];fun_prop
  have cx:Continuous X:=cX w V
  have cy:Continuous Y:=continuous_const.mul (iter f F B w V 3).1
  have ra:1/8≤l ∧ h≤7/8 ∧ l<h:=by cases high <;> norm_num [l,h]
  have q (x:ℝ):r B (f x) (w x) 0 1=Real.sigmoid (X x):=rfl
  change span (fun x=>(Y x+1)/2) (fun x=>(ok x ∧ |X x|≤8) ∧ r B (f x) (w x) 0 1∈Icc l h)
  simp only [q]
  apply LogisticUniformRelay.general_branch cx cy S ra.1 ra.2.1 ra.2.2
  have bounds (x:ℝ) (O:ok x) (R:|X x|≤8) (hi:Real.sigmoid (X x)∈Icc (1/8:ℝ) (7/8)):=
    corridor_edges (band x O) R (by rwa [q])
  have bridge (x:ℝ) (O:ok x):
      ((u x).X (f x) B/B≤ -8/100→Y x≤ -1) ∧ (8/100≤(u x).X (f x) B/B→1≤Y x):=by
    have H:=band x O
    have b:0<B:=by linarith only [H.large]
    have a:0<(f x).a:=by linarith only [H.angle1.1]
    have raw:(f x).a*(u x).lam=(u x).E+(u x).X (f x) B/B:=by dsimp only [State.X,State.second];field_simp [b.ne'];ring
    have E:|(u x).E-(w x).E|≤12*(f x).δ:=by
      have eq:=(three (w x) (f x) B).2.1
      let T:=r B (f x) (w x)
      have pr (k:ℕ) (i:Fin 3):T k i∈Icc (0:ℝ) 1:=Reset.probabilities B (f x) (orbit B (f x) (w x) k) i
      rw [H.pitch] at eq
      have en:(u x).E-(w x).E=(f x).δ*(T 0 1+T 1 1+T 2 1-4*(T 0 2+T 1 2+T 2 2)):=by dsimp only [u,T] at *;dsimp only [e₂,e₃] at eq;linear_combination eq
      rw [en,abs_mul,abs_of_nonneg H.delta.1];rw [mul_comm (12:ℝ)];apply mul_le_mul_of_nonneg_left _ H.delta.1
      apply abs_le.mpr;constructor <;> linarith only [(pr 0 1).1,(pr 1 1).1,(pr 2 1).1,(pr 0 1).2,(pr 1 1).2,(pr 2 1).2,(pr 0 2).1,(pr 1 2).1,(pr 2 2).1,(pr 0 2).2,(pr 1 2).2,(pr 2 2).2]
    constructor
    · intro zz
      have l:(u x).lam≤ -1/100:=by apply (mul_le_mul_iff_right₀ a).mp;rw [raw];linarith only [zz,(abs_le.mp E).2,H.energy.2,H.delta.2,H.angle1.2]
      dsimp only [Y];nlinarith only [mul_le_mul_of_nonneg_left l b.le,H.large]
    · intro zz
      have l:1/100≤(u x).lam:=by apply (mul_le_mul_iff_right₀ a).mp;rw [raw];linarith only [zz,(abs_le.mp E).1,H.energy.1,H.delta.2,H.angle1.2]
      dsimp only [Y];nlinarith only [mul_le_mul_of_nonneg_left l b.le,H.large]
  cases high with
  | true=>
    left;intro x O R;constructor
    · intro z;change Real.sigmoid (X x)=55/100 at z
      exact (bridge x O).1 ((bounds x O R (by rw [z];norm_num)).2.2.1 ((q x).trans z))
    · intro z;change Real.sigmoid (X x)=86/100 at z
      exact (bridge x O).2 ((bounds x O R (by rw [z];norm_num)).2.2.2 ((q x).trans z))
  | false=>
    right;intro x O R;constructor
    · intro z;change Real.sigmoid (X x)=14/100 at z
      exact (bridge x O).2 ((bounds x O R (by rw [z];norm_num)).1 ((q x).trans z))
    · intro z;change Real.sigmoid (X x)=37/100 at z
      exact (bridge x O).1 ((bounds x O R (by rw [z];norm_num)).2.1 ((q x).trans z))
end LogisticUniformCollision.Warm
