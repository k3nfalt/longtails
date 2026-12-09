import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
namespace LogisticUniformCollision
namespace Warm
open Replay
noncomputable def W (w:State) (f:Frame):=w.h-(f.K+f.b/f.a)*w.E
lemma third (w:State) (f:Frame) (B:ℝ) (a:f.a≠0):
    B*w.third f=B*W w f-f.b/f.a*w.X f B:=by
  dsimp [W,State.third,State.X,State.second]; field_simp [a];ring
lemma third_next (w:State) (f:Frame) (B:ℝ) (a:f.a≠0):
    B*(realStep B f w).third f=B*(W w f-f.b+f.d*(weights B f w 1))
      -f.b/f.a*w.X f B+B*(f.b*(1-weights B f w 0)+f.z*weights B f w 2):=by
  have d:=(Frame.algebra f).1;have z:=(Frame.algebra f).2.1
  have e:=third w f B a
  dsimp only [realStep,State.add,State.third] at *
  linear_combination e + B*weights B f w 1*d+B*weights B f w 2*z
lemma tangent (w:State) (f:Frame) (B q₁ q₂ q₃:ℝ):
    (w.add f q₁ q₂ q₃).X f B=w.X f B+B*(f.a*q₁-q₂-f.d*q₃):=by
  dsimp [State.X,State.second,State.add,Frame.a,Frame.d];ring
noncomputable def r (B:ℝ) (f:Frame) (w:State) (j:ℕ) (i:Fin 3):ℝ:=weights B f (orbit B f w j) i
def e₁ (Q:ℕ→Fin 3→ℝ):=Q 0 0-1+Q 1 0+(Q 2 0-1)
def e₂ (Q:ℕ→Fin 3→ℝ):=Q 1 1-1+Q 2 1
def e₃ (Q:ℕ→Fin 3→ℝ):=Q 0 2+Q 2 2
lemma three (w:State) (f:Frame) (B:ℝ):
    let Q:=r B f w
    let u:=orbit B f w 3
    u.X f B=w.X f B+B*(2*f.a-1-Q 0 1-f.d*Q 1 2+f.a*e₁ Q-e₂ Q-f.d*e₃ Q) ∧
    u.E=w.E+f.δ*(1+Q 0 1-f.k*Q 1 2+e₂ Q-f.k*e₃ Q) ∧ u.h=w.h+f.s*(Q 1 2+e₃ Q):=by
  intro Q u
  have a (j:ℕ):(orbit B f w (j+1)).X f B=(orbit B f w j).X f B+B*(f.a*Q j 0-Q j 1-f.d*Q j 2):=by
    dsimp only [orbit, Q,r];rw [Function.iterate_succ_apply'];apply tangent
  have e (j:ℕ):(orbit B f w (j+1)).E=(orbit B f w j).E+f.δ*(Q j 1-f.k*Q j 2):=by
    dsimp only [orbit,Q,r];rw [Function.iterate_succ_apply'];rfl
  have h (j:ℕ):(orbit B f w (j+1)).h=(orbit B f w j).h+f.s*Q j 2:=by
    dsimp only [orbit,Q,r];rw [Function.iterate_succ_apply'];rfl
  change (orbit B f w 3).X f B=(orbit B f w 0).X f B+_ ∧
    (orbit B f w 3).E=(orbit B f w 0).E+_ ∧ (orbit B f w 3).h=(orbit B f w 0).h+_
  dsimp only [e₁,e₂,e₃]
  exact ⟨by linear_combination a 0+a 1+a 2,by linear_combination e 0+e 1+e 2,by linear_combination h 0+h 1+h 2⟩
end Warm
end LogisticUniformCollision
