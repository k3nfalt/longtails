import LongTails.Proofs.SeparableLogisticRelay.CollisionSaturated
namespace LogisticUniformCollision
namespace Replay
lemma travel {f:Frame} {B m v0:ℝ} (q:State) (C:Coeff f) (b:0≤B) (_m0:0≤m) (p:ℕ→State) (fired:ℕ→Fin 3→ℝ)
    (aa:|f.θ|≤1) (δ:|f.δ|≤1/2) (k:f.k=4) (s:|f.s|≤1) (N:ℕ) (init:Close v0 q (p 0)) (vpos:0≤v0)
    (small:11*(v0+3*(N:ℝ)*Real.exp (-(B*m)))≤m)
    (signed : ∀ j<N,∀ i,(fired j i=0 ∧ 2*m≤margin (p j) f i) ∨
      (fired j i=1 ∧ margin (p j) f i≤ -(2*m)))
    (step:∀ j<N,p (j+1)=(p j).add f (fired j 0) (fired j 1) (fired j 2)) :
    ∀ j≤N,Close (v0+3*(j:ℝ)*Real.exp (-(B*m))) (orbit B f q j) (p j) := by
  let e:=Real.exp (-(B*m))
  have ep:0<e:=Real.exp_pos _
  intro j
  induction j with
  | zero => intro _;simpa [orbit] using init
  | succ j ih =>
    intro jt
    have jn:j<N:=by omega
    have D:=ih jn.le
    let v:=orbit B f q j
    have cast :(j:ℝ)≤N:=by exact_mod_cast jn.le
    have bound:11*(v0+3*(j:ℝ)*e)≤m:=by nlinarith only [small,mul_le_mul_of_nonneg_right cast ep.le]
    have dif (i:Fin 3) : |weights B f v i-fired j i|≤e := by
      have h:=abs_le.mp ((allMove D C (by positivity) i).trans bound)
      have eq : weights B f v i=Real.sigmoid (-(B*margin v f i)) := by fin_cases i <;> rfl
      rw [eq];apply binary b
      rcases signed j jn i with a|a
      · exact Or.inl ⟨a.1,by dsimp only [v] at *;linarith only [h.1,a.2]⟩
      · exact Or.inr ⟨a.1,by dsimp only [v] at *;linarith only [h.2,a.2]⟩
    have rise:=addClose D ep.le aa δ k s _ _ dif
    rw [step j jn]
    unfold orbit at *
    rw [Function.iterate_succ_apply']
    convert rise using 1
    · dsimp only [e];push_cast;ring
    · rfl
end Replay
end LogisticUniformCollision
