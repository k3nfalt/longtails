import LongTails.Proofs.SeparableLogisticRelay.RelayRampChart
namespace LogisticUniformCollision.Adjustable
open _root_.LogisticUniformCollision.Balanced Replay Real Set
lemma quiet {B R:ℝ} {f:Frame} {w:State} (C:Coeff f) (bp:1≤B) (raw:|u f w B|≤R)
    (cap:U f w B≤B) (clear:R+10*log B≤B*w.h):
    B*weights B f w 2≤1:=by
  have pos:0<B:=zero_lt_one.trans_le bp
  have ln:0≤log B:=log_nonneg bp
  have e:y f w B≤log B:=by have s:=log_le_log (exp_pos _) cap;simpa only [U,log_exp] using s
  have b:|f.b|≤1:=abs_le.mpr ⟨by linarith only [C.bb.1],by linarith only [C.bb.2]⟩
  have r:|f.b*u f w B|≤R:=by rw [abs_mul];simpa only [one_mul] using mul_le_mul b raw (abs_nonneg _) zero_le_one
  have ky:f.K*y f w B≤9*log B:=(mul_le_mul_of_nonneg_left e C.kk.1).trans (mul_le_mul_of_nonneg_right C.kk.2 ln)
  have l:log B≤B*w.third f:=by
    change |f.b*(B*w.lam)|≤R at r;change f.K*(B*w.E)≤9*log B at ky
    dsimp only [State.third];nlinarith only [clear,(abs_le.mp r).2,ky]
  have z:exp (-(B*w.third f))≤1/B:=by
    have ex:=exp_le_exp.mpr (neg_le_neg l);rwa [Real.exp_neg (log B),exp_log pos,←one_div] at ex
  have sig:weights B f w 2≤exp (-(B*w.third f)):=by
    have est:|sigmoid (-(B*w.third f))-0|≤exp (-(B*w.third f)):=Replay.binary pos.le (Or.inl ⟨rfl,le_rfl⟩)
    change sigmoid _≤_;linarith only [(abs_le.mp est).2]
  exact (by have t:weights B f w 2*B≤1:=(le_div_iff₀ pos).mp (sig.trans z);rwa [mul_comm] at t)
end LogisticUniformCollision.Adjustable
