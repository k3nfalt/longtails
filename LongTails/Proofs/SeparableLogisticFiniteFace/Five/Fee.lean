import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Certificate
import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Ledger

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

set_option maxHeartbeats 0 in
private lemma verified : Sound start := by run_tac certify

lemma exactFee : Five.ExactFee := by
  intro C H w d z r m A hC hH size hw w2 dl dh zl zh rl rh a0 au hm hc hd hp
  let x : CloudBox ℝ := ⟨z,r,C,H,w,d,A⟩
  have valid : start.Holds x := by
    dsimp [start,CloudBox.Holds,Span.Holds,x,val,scale]
    norm_num
    exact ⟨⟨by linarith only [zl],zh⟩,⟨rl,by linarith only [rh]⟩,⟨hC,by linarith⟩,⟨hH,by linarith⟩,⟨hw,w2⟩,⟨dl,dh⟩,a0,au⟩
  have g : Geometry x m := by
    refine ⟨hd,hc,?_,?_,dh,hH,hw,dl⟩
    · norm_num at hm ⊢; exact hm
    · dsimp only [x]; norm_num at hp ⊢; exact hp
  have pay := verified x m valid g
  rcases pay with bad|hl|hl
  · exact (not_lt_of_ge size bad).elim
  · left
    unfold direct at hl
    have v : newWork val x = Five.now w d z r := by
      norm_num [newWork,reach,K,Five.now,Five.avoid,x,val,scale,pow_two]
    rw [v] at hl
    norm_num [x,L,B,val,scale] at hl
    rcases le_total 0 (Five.now w d z r) with h|h
    · rw [max_eq_right h]; linarith only [hl]
    · rw [max_eq_left h]
      have t : 0 ≤ (w+d)*(2*(C+H)+w+d) := by positivity
      nlinarith only [t,dl,hw]
  · right
    unfold prefixGain at hl
    have v : newWork val x = Five.now w d z r := by
      norm_num [newWork,reach,K,Five.now,Five.avoid,x,val,scale,pow_two]
    have p : oldWork val x = Five.pre C H := by
      norm_num [oldWork,Five.pre,x,val,scale,pow_two]
    rw [v,p] at hl
    norm_num [x,L,B,val,scale] at hl
    rcases le_total 0 (Five.pre C H+Five.now w d z r-3*A/4) with h|h
    · rw [max_eq_right h]; linarith only [hl]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (C+H+w+d),dl,hw,hC,hH]

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds
