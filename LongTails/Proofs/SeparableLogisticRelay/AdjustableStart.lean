import LongTails.Proofs.SeparableLogisticRelay.CollisionCalendar
import Mathlib.Tactic
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def mix (M k:ℝ) (s δ:ℝ) : State:=⟨1/8,δ*((1-k)*M),s*M⟩
noncomputable def target (M t e:ℝ) (m:ℕ) :=((m:ℝ)+1+M-e)/(M+t)
lemma amount {M t e K:ℝ} (large:100≤M) (tpos:0<t) (_tu:t≤1) (base:1≤K) (ep:0≤e):
    let y:=(K-1)*M+K*t+e-1
    let m:=⌊y⌋₊
    (-1)/(M+t)≤target M t e m-K ∧ target M t e m-K≤1/(M+t) ∧
      (m:ℝ)+1+(1-target M t e m)*M-target M t e m*t=e:=by
  intro y m
  have pos:0<M+t:=by linarith only [large,tpos]
  have ylow:-1≤y:=by
    dsimp only [y];nlinarith only [mul_nonneg (sub_nonneg.mpr base) (by linarith only [large] : 0≤M),
      mul_nonneg (by linarith only [base] : 0≤K) tpos.le,ep]
  have lower:y-1≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one y]
  have upper:(m:ℝ)≤y+1:=by
    by_cases h:0≤y
    · linarith only [Nat.floor_le h]
    · dsimp only [m];rw [Nat.floor_of_nonpos (le_of_not_ge h)];push_cast;linarith only [ylow]
  have eq:target M t e m*(M+t)=(m:ℝ)+1+M-e:=div_mul_cancel₀ _ pos.ne'
  refine ⟨(div_le_iff₀ pos).mpr ?_,(le_div_iff₀ pos).mpr ?_,?_⟩
  · dsimp only [y] at lower;nlinarith only [eq,lower]
  · dsimp only [y] at upper;nlinarith only [eq,upper]
  · nlinarith only [eq]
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
