import LongTails.Proofs.SeparableLogisticRelay.RelayWarmBand

namespace LogisticUniformCollision.ShortSeed

open Replay Warm Real Set

lemma low_near {B:ℝ} {f:Frame} {w:State} (large:10^8≤B) (noise:exp (-B/1000)≤1/1000000)
    (C:Coeff f) (k:f.k=4) (th:f.θ∈Icc (74/100:ℝ) (3/4))
    (d:f.δ∈Icc (0:ℝ) (1/1000000)) (s:0≤f.s) (h:0≤w.h)
    (e:-(3/100:ℝ)≤w.E) (raw:|w.X f B|≤8) (depth:B*w.E≤ -100)
    (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)) : Near B f w (1/1000000) :=by
  have bp : 0<B:=by linarith only [large]
  have ap:0<f.a:=by linarith only [C.aa.1]
  have en:w.E≤0:=nonpos_of_mul_nonpos_right (by linarith only [depth]) bp
  have eq : f.a*(B*w.lam)=w.X f B+B*w.E :=by dsimp only [State.X,State.second];ring
  have bl:B*w.lam≤0:=nonpos_of_mul_nonpos_right (by linarith only [eq,(abs_le.mp raw).2,depth]) ap
  have ln:w.lam≤0:=nonpos_of_mul_nonpos_right bl bp
  have first:B*w.first≤ -30:=by dsimp only [State.first];linarith only [depth,bl]
  have K : 1≤f.K:=by dsimp only [Frame.K];rw [k];linarith only [th.1]
  have kk:=mul_le_mul_of_nonpos_right K (show B*w.E≤0 by linarith only [depth])
  have bb:=mul_nonpos_of_nonneg_of_nonpos (by linarith only [C.bb.1]:0≤f.b) bl
  have last: -(B*w.third f)≤ -30:=by dsimp only [State.third];nlinarith only [kk,bb,depth,mul_nonneg bp.le h]
  have bound {z:ℝ} (low:z≤ -30):sigmoid z≤1/1000000:=by
    apply (Damping.sigmoid_bounds (show z≤0 by linarith only [low])).2.trans
    apply (exp_le_exp.mpr low).trans
    rw [exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<1000000)]
    have m:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) exp_one_gt_two.le 30
    rw [←exp_nat_mul] at m;norm_num at m ⊢;linarith only [m]
  have f0 : 1-r B f w 0 0≤1/1000000:=by
    change 1-sigmoid (-(B*w.first))≤_
    rw [sigmoid_neg];linarith only [bound first]
  have f2 : r B f w 0 2≤1/1000000:=bound last
  have mag:|w.X f B/B|≤1/1000000:=by rw [abs_div,abs_of_pos bp,div_le_iff₀ bp];linarith only [large,raw]
  have chart:f.a*w.lam=w.E+w.X f B/B:=by dsimp [State.X,State.second];field_simp [bp.ne'];ring
  have ll : -(31/1000:ℝ)≤w.lam:=by
    apply (mul_le_mul_iff_right₀ ap).mp;rw [chart];nlinarith only [(abs_le.mp mag).1,e,C.aa.1]
  exact near C bp.le noise (by norm_num) k th d s h ⟨by linarith only [e],by linarith only [en]⟩
    ⟨by linarith only [ll],by linarith only [ln]⟩ f0 f2 t

end LogisticUniformCollision.ShortSeed
