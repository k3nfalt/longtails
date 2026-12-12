import LongTails.Proofs.SeparableLogisticRelay.CollisionCalendar
import Mathlib.Tactic
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def mix (M k:ℝ) (s δ:ℝ) : State:=⟨1/8,δ*((1-k)*M),s*M⟩
noncomputable def attained (M k s δ t:ℝ) (m:ℕ):State:=
  ⟨1/8-(3/4)*t,δ*((1-k)*M+1-k*t+m),s*(M+t)⟩
lemma through (f:Frame) (θ:f.θ=3/4) (M t:ℝ) (m:ℕ):
    let w:=mix M f.k f.s f.δ
    let i:=w.add f 0 1 t
    let j:=i.add f 1 0 0
    (fun s:State=>s.add f 1 1 0)^[m] j=attained M f.k f.s f.δ t m:=by
  intro w i j
  induction m with
  | zero => simp only [Function.iterate_zero_apply];dsimp only [w,i,j,mix,State.add,attained];rw [θ];congr 1 <;> push_cast <;> ring
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih]
    dsimp only [State.add,attained];congr 1 <;> push_cast <;> ring
end LogisticUniformCollision.Adjustable
