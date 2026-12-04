import LongTails.Proofs.SeparableLogisticRelay.RelayTiny
import LongTails.Proofs.SeparableLogisticRelay.RelayGhostSecant
namespace LogisticUniformCollision.Warm
open Replay Set LogisticUniformRelay
lemma pivot_mode {B:ℝ} {f:Frame} {w:State} (H:Corridor B f w) (raw:|w.X f B|≤8)
    (tt:r B f w 0 1∈Icc (1/8:ℝ) (7/8)) (out:|(orbit B f w 3).X f B|≤8):
    let t:=r B f w 0 1;let v:=r B f w 1 2
    (t∈Icc (55/100:ℝ) (86/100) → v∈Icc (1/8:ℝ) (7/8)) ∧
    (t∈Icc (14/100:ℝ) (37/100) → 1-v≤1/(10^8*B)):=by
  intro t v
  have b:0<B:=by linarith only [H.large]
  let M:=(orbit B f w 1).third f
  have sig:v=Real.sigmoid (-(B*M)):=rfl
  obtain ⟨mid,Y,_,_⟩:=comparison H.large (by norm_num : (1/1000000:ℝ)≤1/1000000) H.angle1 H.connection H.angle2 H.radius (corridor_near H raw tt) H.pitch raw
  change |M-(W w f-f.b+f.d*t)|≤1/100000 at mid
  change |(orbit B f w 3).X f B/B-(2*f.a-1-t-f.d*v)|≤1/100000 at Y
  have small:|(orbit B f w 3).X f B/B|≤1/10^6:=by rw [abs_div,abs_of_pos b,div_le_iff₀ b];nlinarith only [H.large,out]
  have p:(0:ℝ)≤v:=(Reset.probabilities B f (orbit B f w 1) 2).1
  have dl:=mul_le_mul_of_nonneg_right H.connection.1 p
  have du:=mul_le_mul_of_nonneg_right H.connection.2 p
  constructor
  · intro hi;constructor <;> linarith only [(abs_le.mp Y).1,(abs_le.mp Y).2,(abs_le.mp small).1,(abs_le.mp small).2,H.angle1.1,H.angle1.2,dl,du,hi.1,hi.2]
  · intro lo
    have neg:M≤ -1/1000:=by linarith only [(abs_le.mp mid).2,H.center.2,H.angle2.1,mul_le_mul_of_nonneg_right H.connection.2 (show 0≤t by linarith only [tt.1]),lo.2]
    rw [sig];linarith only [hot b.le neg,ghost_small H.large H.logarithm]
lemma mode_secant {B:ℝ} {f g:Frame} {w v:State} (b:0<B)
    (hz:(r B f w 1 2∈Icc (1/8:ℝ) (7/8) ∧ r B g v 1 2∈Icc (1/8:ℝ) (7/8)) ∨
      (1-r B f w 1 2≤1/(10^8*B) ∧ 1-r B g v 1 2≤1/(10^8*B))):
    let M:=(orbit B f w 1).third f-(orbit B g v 1).third g
    let Q:=r B f w 1 2-r B g v 1 2
    |M|≤10*(|Q|/B) ∨ |Q|≤|M|/100000:=by
  intro M Q
  let A:= -(B*(orbit B f w 1).third f);let Z:= -(B*(orbit B g v 1).third g)
  have eq:|A-Z|=B*|M|:=by
    rw [show A-Z= -(B*M) by dsimp only [A,Z,M];ring,abs_neg,abs_mul,abs_of_pos b]
  change |M|≤10*(|Real.sigmoid A-Real.sigmoid Z|/B) ∨ |Real.sigmoid A-Real.sigmoid Z|≤|M|/100000
  rcases hz with ⟨a,z⟩|⟨a,z⟩
  · left
    have h:=inverse_inner (a:=A) (b:=Z) a z
    rw [eq] at h;rw [←mul_div_assoc,le_div_iff₀ b];linarith only [h]
  · right
    have h:=hot_gate (a:=A) (b:=Z) a z
    rw [eq,show 1/(10^8*B)*(B*|M|)=|M|/10^8 by field_simp [b.ne']] at h
    linarith only [h,abs_nonneg M]
end LogisticUniformCollision.Warm
