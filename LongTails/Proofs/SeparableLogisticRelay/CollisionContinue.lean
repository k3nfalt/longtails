import LongTails.Proofs.SeparableLogisticRelay.CollisionCorner
import LongTails.Proofs.SeparableLogisticRelay.CollisionFar
namespace LogisticUniformCollision
namespace Replay
lemma height (f:Frame) (B:ℝ) (q:State) (t:ℕ) (s:0≤f.s) :
    q.h≤(orbit B f q t).h ∧ (orbit B f q t).h≤q.h+t*f.s := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    let w:=orbit B f q t
    let z:=weights B f w 2
    have hs : (orbit B f q (t+1)).h=w.h+f.s*z := by unfold orbit;rw [Function.iterate_succ_apply'];rfl
    have zp : 0≤z := (Real.sigmoid_pos _).le
    have zu : z≤1 := (Real.sigmoid_lt_one _).le
    rw[hs,Nat.cast_add_one]
    change q.h≤w.h ∧ w.h≤q.h+(t:ℝ)*f.s at ih
    constructor <;> nlinarith only [ih.1,ih.2,mul_nonneg s zp,mul_le_mul_of_nonneg_left zu s]
lemma nextRegion {q:State} {f:Frame} {B x d:ℝ} (U:Region q) (C:Coeff f)
    (b:0<B) (th:|f.θ-3/4|≤1/1000000) (δ:f.δ∈Set.Icc (0:ℝ) (1/1000000)) (k:f.k=4)
    (s:f.s∈Set.Icc (0:ℝ) (1/1000000)) (xp:x∈Set.Icc (0:ℝ) (1/1000)) (dp:d∈Set.Icc (0:ℝ) (1/1000))
    (X:weights B f q 1=x) (D:weights B f (orbit B f q 3) 2=1-d) (noise:33*Real.exp (-B/1000)≤1/1000000)
    (ge : -(20/1000:ℝ)≤q.lam ∧ q.lam≤ -(19/1000:ℝ) ∧ -(20/1000:ℝ)≤q.E ∧ q.E≤ -(19/1000:ℝ))
    (h:q.h+11*f.s≤1/1000) : Region (orbit B f q 11) := by
  have P:=runs U C (K:=11) le_rfl b.le (by linarith only [th])
    ⟨δ.1,by linarith only [δ.2]⟩ k ⟨s.1,by linarith only [s.2]⟩ xp dp X (fun _=>D)
    (by linarith only [noise]) 11 le_rfl
  have near : Close (3*11*Real.exp (-B/1000)) (orbit B f q 11) (q.oldReturn f x d) := P
  have a:=abs_le.mp near.x;have e:=abs_le.mp near.e
  dsimp only [State.oldReturn,State.add] at a e
  have hp:=height f B q 11 s.1
  have t:=abs_le.mp th
  have tz:0≤f.θ := by linarith only [t.1]
  have td:=mul_nonneg tz dp.1
  have tb:=mul_le_mul (show f.θ≤1 by linarith only [t.2]) dp.2 dp.1 zero_le_one
  rw [k] at e
  have w1 : -(13:ℝ)≤(4+x)-4*(4-d) := by linarith only [xp.1,dp.1]
  have w2 : (4+x)-4*(4-d)≤0 := by linarith only [xp.2,dp.2]
  have ex:=mul_le_mul_of_nonneg_left w1 δ.1
  have ey:=mul_nonpos_of_nonneg_of_nonpos δ.1 w2
  refine ⟨?_,?_,?_,?_,U.hl.trans hp.1,hp.2.trans (by simpa using h)⟩
  all_goals nlinarith only [ge.1,ge.2.1,ge.2.2.1,ge.2.2.2,a.1,a.2,e.1,e.2,noise,t.1,t.2,xp.1,xp.2,td,tb,ex,ey,δ.2]
end Replay
end LogisticUniformCollision
