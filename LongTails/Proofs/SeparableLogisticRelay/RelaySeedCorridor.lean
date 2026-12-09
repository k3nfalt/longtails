import LongTails.Proofs.SeparableLogisticRelay.RelaySeedBand
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmBand
namespace LogisticUniformCollision.Param
open Replay Set
lemma seed_corridor {B c e:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (ep:|e|≤μ):
    let J:=rounds B;let f:=frame (V J) c e;let w:=run B f (J+1)
    Warm.Corridor B f w :=by
  intro J f w
  obtain ⟨C,_,_,_,_,cv⟩:=setup large cp ep
  obtain ⟨band,a,bb,d⟩:=seed_band large cp ep
  obtain ⟨E,H⟩:=end_slow large cp ep
  have bp:0<B:=by linarith only [large]
  have lg0:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div bp.ne' (by norm_num : (1000:ℝ)≠0)] at lg0
  have lg1:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)
  have logb:Real.log B≤B/500:=by linarith only [lg0,lg1,large]
  have en:w.E≤ -1/100:=by linarith only [(abs_le.mp E).2]
  have cold:Real.exp (-B/1000)≤1/1000000:=by linarith only [C.ghost,C.delta.2]
  have mm:0≤1-f.a^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr a.2) (by linarith only [a.1]:0≤1+f.a)]
  have sm:1-f.a^2≤2*f.δ:=by dsimp only [Frame.a];nlinarith only [sq_nonneg f.δ]
  have radius:f.z∈Icc (0:ℝ) 1:=by
    dsimp only [Frame.z];rw [C.order]
    have ub:=mul_self_le_mul_self (by linarith only [bb.1]:0≤f.b) bb.2
    constructor <;> nlinarith only [ub,sm,mm,C.scale.1,C.scale.2,C.delta.2,sq_nonneg f.b]
  exact ⟨by linarith only [large],lg,by nlinarith only [mul_le_mul_of_nonneg_left en bp.le,logb,bp],cold,
    a,bb,d,radius,C.coef,C.order,C.phase,C.delta,C.scale.1,H.1,
    ⟨by linarith only [(abs_le.mp E).1],by linarith only [en]⟩,
    ⟨by linarith only [band.1],by linarith only [band.2]⟩⟩
end LogisticUniformCollision.Param
