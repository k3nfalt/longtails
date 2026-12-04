import LongTails.Proofs.SeparableLogisticRelay.ShortWarmSelect

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set

lemma precise_near {B:ℝ} {f:Frame} {w:State} (big:10^8≤B) (lg:100≤log B)
    (noise:exp (-B/1000)≤1/B) (H:LowReady B f w) (temp:B*w.E≤ -(3/5)*log B)
    (raw:|w.X f B|≤8) (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)) : Near B f w (1/B) :=by
  have bp:0<B:=by linarith only [big]
  have ap:0<f.a:=by linarith only [H.geom.axial.1]
  have en:w.E≤0:=nonpos_of_mul_nonpos_right (by linarith only [H.depth]) bp
  have eq:f.a*(B*w.lam)=B*w.E+w.X f B:=by dsimp only [State.X,State.second];ring
  have Eneg:B*w.E≤0:=by linarith only [temp,lg]
  have bl:B*w.lam≤B*w.E+9:=by
    apply (mul_le_mul_iff_right₀ ap).mp
    nlinarith only [eq,(abs_le.mp raw).2,H.geom.axial.1,mul_le_mul_of_nonpos_right H.geom.axial.2 Eneg]
  have bl0:B*w.lam≤0:=by linarith only [bl,temp,lg]
  have ln:w.lam≤0:=nonpos_of_mul_nonpos_right bl0 bp
  have first:B*w.first≤ -log B:=by dsimp only [State.first];linarith only [temp,bl,lg]
  have K:2≤f.K:=by dsimp only [Frame.K];rw [H.geom.pitch];linarith only [H.phase.1]
  have last: -(B*w.third f)≤ -log B:=by
    dsimp only [State.third]
    nlinarith only [mul_le_mul_of_nonpos_right K Eneg,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤f.b by linarith only [H.geom.cross.1]) bl0,
      temp,mul_nonneg bp.le H.height,lg]
  have cold {z:ℝ} (low:z≤ -log B):sigmoid z≤1/B:=by
    apply (Damping.sigmoid_bounds (show z≤0 by linarith only [lg,low])).2.trans
    apply (exp_le_exp.mpr low).trans_eq;rw [exp_neg,exp_log bp,one_div]
  have f0:1-r B f w 0 0≤1/B:=by
    change 1-sigmoid (-(B*w.first))≤_;rw [sigmoid_neg];linarith only [cold first]
  have f2:r B f w 0 2≤1/B:=cold last
  have mag:|w.X f B/B|≤1/1000000:=by rw [abs_div,abs_of_pos bp,div_le_iff₀ bp];linarith only [big,raw]
  have chart:f.a*w.lam=w.E+w.X f B/B:=by dsimp only [State.X,State.second];field_simp [bp.ne'];ring
  have ll: -(31/1000:ℝ)≤w.lam:=by apply (mul_le_mul_iff_right₀ ap).mp;rw [chart];linarith only [H.energy,(abs_le.mp mag).1,H.geom.axial.1]
  exact near H.coeff bp.le noise ((div_le_iff₀ bp).mpr (by linarith only [big])) H.geom.pitch H.phase H.delta
    H.geom.scale.1 H.height ⟨by linarith only [H.energy],by linarith only [en]⟩
    ⟨by linarith only [ll],by linarith only [ln]⟩ f0 f2 t

end LogisticUniformCollision.ShortSeed
