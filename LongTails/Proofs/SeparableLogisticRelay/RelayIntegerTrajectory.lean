import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerShadow
import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerGeometry
import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerWord
import LongTails.Proofs.SeparableLogisticRelay.CollisionExecution
namespace LogisticUniformCollision.IntegerSeed
open Real Replay LongTails.Proofs.SeparableLogisticMixedWalk LongTails.Proofs.SeparableLogisticMixedRows
noncomputable def steps (f:Frame) (n:Counts) (i:Fin 3):ℝ:=(bit (margin (state n f) f i):ℝ)
lemma add (f g:Frame) (n:Counts):
    state (update f n) g=(state n g).add g (steps f n 0) (steps f n 1) (steps f n 2):=by
  change state (update f n) g=(state n g).add g (bit (state n f).first) (bit ((state n f).second f)) (bit ((state n f).third f))
  dsimp only [state,update,level,State.add];push_cast;congr 1 <;> ring
lemma replay (g:Frame) (w:State) (u v z:ℝ) (i:Fin 3):
    margin (w.add g u v z) g i=margin w g i+∑j,amounts u v z j*gram (Param.lift g) j i:=by
  rw [← Physical.compatible,Param.conjugate,scores_add,Physical.compatible]
lemma state_origin (g:Frame):state origin g=State.start g:=by
  dsimp only [state,origin,level,State.start];push_cast;congr 1 <;> ring
lemma follows {f g:Frame} {B m:ℝ} (bp:0≤B) (mp:0≤m) (T:ℕ)
    (G:∀i j,abs (gram (Param.lift g) i j)≤1)
    (small:3*(T:ℝ)*Real.exp (-(B*m))≤m)
    (signs:∀j<T,∀i,let n:=walk f j;let q:=margin (state n g) g i
      (steps f n i=0 ∧ 2*m≤q) ∨ (steps f n i=1 ∧ q≤ -(2*m))):
    ∀j≤T,∀i,abs (margin (orbit B g (State.start g) j) g i-margin (state (walk f j) g) g i)
      ≤3*(j:ℝ)*Real.exp (-(B*m)):=by
  let Y j:=margin (state (walk f j) g) g
  let X j:=margin (orbit B g (State.start g) j) g
  let v j i:=steps f (walk f j) i
  apply saturated_shadow B m bp mp T (gram (Param.lift g)) G Y X v
  · change margin (State.start g) g=margin (state origin g) g;rw [state_origin]
  · intro j _ i;dsimp only [Y];rw [walk_succ,add,replay]; congr 1
  · intro j _ i
    rw [show X (j+1) i=exactStep (Param.lift g) B (X j) i by
      dsimp only [X,orbit];rw [Function.iterate_succ_apply',Physical.rec]]
    rfl
  · exact signs
  · exact small
end LogisticUniformCollision.IntegerSeed
