import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticCornerTest

def test (c X Y t D s : ℝ) : Prop :=
  ∀ u v w : ℝ,0≤u → 0≤v → 0≤w → (u+v+s*w)^2 ≤ c*(X*u^2+Y*v^2-2*t*u*v+D*w^2)

lemma bounded {c X Y t D s : ℝ} (hc : 0<c) (hX : 0<X) (hY : 0<Y) (ht : 0≤t) (hs : 0<s)
    (h : test c X Y t D s) :
    0<D ∧ 0<X*Y-t^2 ∧ (X+Y+2*t)*D+s^2*(X*Y-t^2) ≤ c*(X*Y-t^2)*D := by
  have hD : 0<D := by
    have hh := h 0 0 1 le_rfl le_rfl zero_le_one
    norm_num at hh
    exact pos_of_mul_pos_right ((sq_pos_of_pos hs).trans_le hh) hc.le
  let F := X+Y+2*t
  let K := X*Y-t^2
  have hp : 0<F := by dsimp only [F]; positivity
  have hK : 0<K := by
    have hh := h (Y+t) (X+t) 0 (by positivity) (by positivity) le_rfl
    have he : F^2≤c*F*K := by dsimp [F,K]; nlinarith only [hh]
    exact pos_of_mul_pos_right ((sq_pos_of_pos hp).trans_le he) (mul_pos hc hp).le
  have H := h ((Y+t)*D) ((X+t)*D) (s*K) (by positivity) (by positivity) (by positivity)
  let P := F*D+s^2*K
  have hP : 0<P := by dsimp only [P]; positivity
  have eq₁ : (Y+t)*D+(X+t)*D+s*(s*K)=P := by dsimp only [F,P]; ring
  have eq₂ : X*((Y+t)*D)^2+Y*((X+t)*D)^2-2*t*((Y+t)*D)*((X+t)*D)+D*(s*K)^2=K*D*P := by
    dsimp only [F,P,K]; ring
  rw [eq₁,eq₂,pow_two,mul_comm P P,← mul_assoc] at H
  refine ⟨hD,hK,?_⟩
  have hh := (mul_le_mul_iff_left₀ hP).mp H
  simpa only [P,F,K,mul_assoc] using hh

end LongTails.Proofs.SeparableLogisticCornerTest
