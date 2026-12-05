import LongTails.Proofs.SeparableLogisticRelay.AdjustableKick
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalState

namespace LogisticUniformCollision.Balanced.Wide.Variable

open Replay Param Real Set

lemma perform {B D ν:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k∈Icc (5/4:ℝ) (13/10))
    (theta:f.θ=3/4) (δ:f.δ∈Icc (0:ℝ) (1/100000)) (axis:f.s∈Icc (0:ℝ) f.δ)
    (noise:exp (-B/1000)≤ν) (nu:ν≤Reset.ε₀) (available:1≤ν*exp (log B-100)) (heat:1000≤D) (band:1000*D≤log B)
    (ht:100*log B≤B*w.h) (top:w.h≤3/10) (en:y f w B∈Icc (log B-100) (log B+D/100+1)) (raw:|u f w B|≤5*log B)
    (selected:weights B f w 1∈Icc (18/100:ℝ) (32/100)):AdjustableReset.Return B f w ν:=by
  have bp:0<B:=by linarith only [b]
  have nn:0≤ν:=(exp_pos _).le.trans noise
  have lg:1000≤log B:=by linarith only [heat,band]
  have up:y f w B≤2*log B:=by linarith only [en.2,heat,band]
  have room:=log_room b
  have l:|w.lam|≤1/1000:=by
    change |B*w.lam|≤5*log B at raw
    rw [abs_mul,abs_of_pos bp] at raw
    apply (mul_le_mul_iff_right₀ bp).mp;nlinarith only [room,raw,lg]
  have E:w.E∈Icc (-1/1000:ℝ) (1/1000):=by
    constructor <;> apply (mul_le_mul_iff_right₀ bp).mp <;> dsimp only [y] at en up <;> nlinarith only [en.1,up,room,lg,bp]
  have height:0≤w.h:=nonneg_of_mul_nonneg_right (by linarith only [ht,lg]) bp
  have avail:1≤ν*U f w B:=available.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr en.1) nn)
  have floor:10≤U f w B:=by change 10≤exp _;linarith only [add_one_le_exp (y f w B),lg,en.1]
  have left:=Adjustable.selected_cold (by linarith only [C.aa.1]) floor avail selected.1
  have cold:=quiet C b ht (by linarith only [(abs_le.mp raw).2,lg]) up
  have cheap:exp (log B-100)≤B:=(exp_le_exp.mpr (show log B-100≤log B by linarith)).trans_eq (exp_log bp)
  have nb:1≤ν*B:=available.trans (mul_le_mul_of_nonneg_left cheap nn)
  have bv:B≤B^32:=by simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [b]:1≤B) (by decide:1≤32)
  have right:weights B f w 2≤ν:=cold.trans ((one_div_le_one_div_of_le bp bv).trans ((div_le_iff₀ bp).mpr nb))
  exact AdjustableReset.four C bp.le noise pitch theta nu δ axis E ⟨height,top⟩ ⟨by linarith only [(abs_le.mp l).1],l |> abs_le.mp |>.2⟩ ⟨left,selected,right⟩

lemma renew {B D ν:ℝ} {f:Frame} {w:State} (bp:0<B) (dp:0<f.δ) (D0:10000≤D) (band:1000*D≤log B)
    (tune:64*ν≤f.k-5/4) (temp:D≤(B*f.δ)*(f.k-5/4)) (up:4*((B*f.δ)*(f.k-5/4))≤log B)
    (pay:f.δ*(1+5*log B)≤1) (seed:8*(B*f.δ)≤exp (log B/4))
    (range:y f w B∈Icc (log B-100) (log B+D/100+1))
    (raw:|u f w B|≤5*log B) (last:|u f (orbit B f w 4) B|≤1) (ret:AdjustableReset.Return B f w ν):
    8*(B*f.δ)≤U f (orbit B f w 4) B ∧ 1600*U f (orbit B f w 4) B≤B:=by
  let p:=orbit B f w 4
  have pos:0<f.k-5/4:=pos_of_mul_pos_right (by linarith only [temp,D0]:0<(B*f.δ)*(f.k-5/4)) (mul_pos bp dp).le
  obtain ⟨a,b⟩:=Adjustable.kick bp dp rfl pos tune (by linarith only [D0,temp]) pay raw last ret
  change -2*((B*f.δ)*(f.k-5/4))≤y f p B-y f w B at a
  change y f p B-y f w B≤ -((B*f.δ)*(f.k-5/4))/2 at b
  have low:log B/4≤y f p B:=by linarith only [a,range.1,band,D0,up]
  have high:y f p B+2000≤log B:=by linarith only [b,range.2,temp,D0]
  refine ⟨seed.trans (exp_le_exp.mpr low),?_⟩
  have l:=exp_le_exp.mpr high
  rw [exp_add,exp_log bp] at l
  have k:1600≤exp (2000:ℝ):=by linarith only [add_one_le_exp 2000]
  change 1600*exp (y f p B)≤_;nlinarith only [l,mul_le_mul_of_nonneg_right k (exp_pos (y f p B)).le]

end LogisticUniformCollision.Balanced.Wide.Variable
