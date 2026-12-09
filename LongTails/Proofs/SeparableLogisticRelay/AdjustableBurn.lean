import LongTails.Proofs.SeparableLogisticRelay.AdjustableTape
import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerTrajectory
namespace LogisticUniformCollision.Adjustable
open Replay Real Set LongTails.Proofs.SeparableLogisticMixedWalk LongTails.Proofs.SeparableLogisticMixedRows
lemma burn {B:ℝ} (bp:0≤B) {f:Frame} (J:ℕ) (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10))
    (dp:0<f.δ) (du:f.δ≤1/1000) (sp:0≤f.s) (tap:|total J*drift f-f.b/8|≤f.δ)
    (G:∀i j,|gram (Param.lift f) i j|≤1)
    (cold:3*((11*J+6:ℕ):ℝ)*exp (-(B*(f.δ/4)))≤f.δ/4):
    ∀j≤11*J+6,∀i,|margin (orbit B f (State.start f) j) f i-margin (tape f j) f i|≤3*(j:ℝ)*exp (-(B*(f.δ/4))):=by
  let X:=fun i=>margin (orbit B f (State.start f) i) f
  let Y:=fun i=>margin (tape f i) f
  apply IntegerSeed.saturated_shadow B _ bp (by positivity) _ (gram (Param.lift f)) G Y X dose
  · change margin (State.start f) f=margin (point f 0 0) f;rw [first f θ]
  · intro t _ i;dsimp only [Y];rw [next f θ, IntegerSeed.replay]
    congr 1
  · intro t _ i
    rw [show X (t+1) i=exactStep (Param.lift f) B (X t) i by dsimp only [X,orbit];rw [Function.iterate_succ_apply',Physical.rec]]
    rfl
  · intro t lt i
    rcases guard lt θ kr dp.le du sp tap with ⟨row,one,two,three⟩|⟨row,one,two,three⟩
    · fin_cases i
      · right;exact ⟨by simp [dose,row],by change (tape f t).first≤_;linarith only [one,du]⟩
      · left;exact ⟨by simp [dose,row],by change _≤(tape f t).second f;linarith only [two,du]⟩
      · left;exact ⟨by simp [dose,row],by change _≤(tape f t).third f;linarith only [three,du]⟩
    · fin_cases i
      · left;exact ⟨by simp [dose,row],by change _≤(tape f t).first;linarith only [one,du]⟩
      · right;exact ⟨by simp [dose,row],by change (tape f t).second f≤_;linarith only [two,du]⟩
      · right;exact ⟨by simp [dose,row],by change (tape f t).third f≤_;linarith only [three,dp]⟩
  · exact cold
end LogisticUniformCollision.Adjustable
