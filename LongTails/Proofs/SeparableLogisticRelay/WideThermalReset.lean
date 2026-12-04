import LongTails.Proofs.SeparableLogisticRelay.WideThermalState

namespace LogisticUniformCollision.Balanced.Wide

open Replay Param Real Set

lemma reset {B β:ℝ} {f:Frame} {w:State} (b:10^50≤B) (g:ThermalCore B β f) (heat:1000≤β) (band:1000*β≤log B)
    (height:w.h∈Icc (1/8:ℝ) (3/10)) (en:y f w B∈Icc (log B-100) (log B+β/100+1)) (raw:|u f w B|≤5*log B)
    (selected:weights B f w 1∈Icc (18/100:ℝ) (32/100)):Reset.Returning B f w:=by
  have bp:0<B:=by linarith only [b]
  have lg:1000≤log B:=by linarith only [heat,band]
  have m:100000*log B≤B:=log_room b
  have h:|w.lam|≤1/1000:=by
    change |B*w.lam|≤5*log B at raw
    rw [abs_mul,abs_of_pos bp] at raw
    apply (mul_le_mul_iff_right₀ bp).mp
    nlinarith only [m,raw,lg]
  have y0:0≤w.E:=by apply (mul_nonneg_iff_of_pos_left bp).mp;change 0≤y f w B;linarith only [en.1,lg]
  have y1:w.E≤1/1000:=by apply (mul_le_mul_iff_right₀ bp).mp;change y f w B≤B*(1/1000);nlinarith only [m,en.2,heat,band]
  have active:10^6≤U f w B:=by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp

    rw [log_pow,log_exp,Nat.cast_ofNat];linarith only [en.1,lg,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  have large:U f w B≤B^2:=by
    rw [←exp_log bp,←exp_nat_mul]
    change exp (y f w (exp (log B)))≤exp _
    rw [exp_log bp];apply exp_le_exp.mpr;norm_num only [Nat.cast_ofNat];linarith only [en.2,band,heat]
  have size:2*(1+log (B^2))≤5*log B:=by rw [log_pow,Nat.cast_ofNat];linarith only [lg]
  have cold:=normalized_cold g.c b height.1 (abs_le.mp h).2 y1
  have rc:weights B f w 2≤Reset.ε₀:=by apply (mul_le_mul_iff_right₀ bp).mp;dsimp only [Reset.ε₀];linarith only [cold,b]
  exact Reset.four g.c bp.le g.noise g.k g.phase g.δ g.s ⟨by linarith only [y0],y1⟩ height
    ⟨by linarith only [(abs_le.mp h).1],(abs_le.mp h).2⟩ ⟨(launch_pivot g.c.aa.1 active large size).2.2 selected.1,selected,rc⟩

lemma returned {B β:ℝ} {f:Frame} {w:State} (bp:0<B) (heat:1000≤β) (_band:1000*β≤log B) (sc:B*f.δ=β)
    (en:y f w B∈Icc (log B-100) (log B+β/100+1)) (ret:Reset.Returning B f w):
    y f (orbit B f w 4) B∈Icc (log B-4*β) (log B-β):=by
  obtain ⟨l,h⟩:=ret.energy
  have lo:=mul_le_mul_of_nonneg_left l bp.le;have hi:=mul_le_mul_of_nonneg_left h bp.le
  dsimp only [y] at en ⊢;constructor <;> nlinarith only [lo,hi,sc,heat,en.1,en.2]

end LogisticUniformCollision.Balanced.Wide
