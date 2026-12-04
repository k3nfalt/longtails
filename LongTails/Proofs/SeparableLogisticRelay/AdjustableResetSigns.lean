import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision.AdjustableReset
open Real Set Replay
def left (B:ℝ) (f:Frame) (w:State) (e:ℝ):Prop:=
  1-e≤weights B f w 0 ∧ weights B f w 1≤e ∧ weights B f w 2≤e
def right (B:ℝ) (f:Frame) (w:State) (e:ℝ):Prop:=
  weights B f w 0≤e ∧ 1-e≤weights B f w 1 ∧ 1-e≤weights B f w 2
lemma shifted {B e:ℝ} {f:Frame} {w:State} (C:Coeff f) (bp:0≤B) (noise:exp (-B/1000)≤e)
    (E:w.E∈Icc (-(1/100):ℝ) (1/100)) (h:w.h∈Icc (0:ℝ) (31/100)):
    (w.lam≤ -(16/100) → left B f w e) ∧ (64/100≤w.lam → right B f w e):=by
  constructor
  · intro l
    have aa:=mul_le_mul_of_nonneg_left l (by linarith only [C.aa.1]:0≤f.a)
    have bb:=mul_le_mul_of_nonneg_left l (by linarith only [C.bb.1]:0≤f.b)
    have ee:=mul_le_mul_of_nonneg_left E.2 C.kk.1
    have i:w.first≤ -1/1000:=by dsimp [State.first];linarith only [l,E.2]
    have j:1/1000≤w.second f:=by dsimp [State.second];nlinarith only [aa,C.aa.1,E.1]
    have k:1/1000≤w.third f:=by dsimp [State.third];nlinarith only [bb,C.bb.1,ee,C.kk.2,h.1]
    exact ⟨(sub_le_sub_left noise 1).trans (hot bp i),(cold bp j).trans noise,(cold bp k).trans noise⟩
  · intro l
    have aa:=mul_le_mul_of_nonneg_left l (by linarith only [C.aa.1]:0≤f.a)
    have bb:=mul_le_mul_of_nonneg_left l (by linarith only [C.bb.1]:0≤f.b)
    have ee:=mul_le_mul_of_nonneg_left E.1 C.kk.1
    have i:1/1000≤w.first:=by dsimp [State.first];linarith only [l,E.1]
    have j:w.second f≤ -1/1000:=by dsimp [State.second];nlinarith only [aa,C.aa.1,E.2]
    have k:w.third f≤ -1/1000:=by dsimp [State.third];nlinarith only [bb,C.bb.1,ee,C.kk.2,h.2]
    exact ⟨(cold bp i).trans noise,(sub_le_sub_left noise 1).trans (hot bp j),(sub_le_sub_left noise 1).trans (hot bp k)⟩
lemma motion (B:ℝ) (f:Frame) (w:State) (n:ℕ) (kp:f.k∈Icc (0:ℝ) 4) (dp:0≤f.δ) (sp:0≤f.s):
    let v:=orbit B f w n
    w.E-4*n*f.δ≤v.E ∧ v.E≤w.E+n*f.δ ∧ w.h≤v.h ∧ v.h≤w.h+n*f.s:=by
  intro v
  induction n with
  | zero=>simp [v,orbit]
  | succ n ih=>
    let q:=orbit B f w n
    obtain ⟨_,eu,hu⟩:=Reset.raw_step B f w n
    change (orbit B f w (n+1)).E=q.E+f.δ*(weights B f q 1-f.k*weights B f q 2) at eu
    change (orbit B f w (n+1)).h=q.h+f.s*weights B f q 2 at hu
    have v1:=Reset.probabilities B f q 1;have v2:=Reset.probabilities B f q 2
    have du:=mul_le_mul kp.2 v2.2 v2.1 (show 0≤(4:ℝ) by norm_num)
    have gain: -4≤weights B f q 1-f.k*weights B f q 2:=by linarith only [du,v1.1]
    have slow:weights B f q 1-f.k*weights B f q 2≤1:=by nlinarith only [v1.2,mul_nonneg kp.1 v2.1]
    change w.E-4*(n:ℝ)*f.δ≤q.E ∧ q.E≤w.E+n*f.δ ∧ w.h≤q.h ∧ q.h≤w.h+n*f.s at ih
    dsimp only [v];push_cast
    exact ⟨by nlinarith only [eu,ih.1,mul_le_mul_of_nonneg_left gain dp],
      by nlinarith only [eu,ih.2.1,mul_le_mul_of_nonneg_left slow dp],
      by nlinarith only [hu,ih.2.2.1,mul_nonneg sp v2.1],by nlinarith only [hu,ih.2.2.2,mul_le_mul_of_nonneg_left v2.2 sp]⟩
end LogisticUniformCollision.AdjustableReset
