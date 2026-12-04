import LongTails.Proofs.SeparableLogisticRelay.ShortSeedCorridor

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set

lemma early {B c δ x:ℝ} (big:10^80≤B) (lg:1≤log B) (dp:0<δ) (beta:1≤B*δ)
    (band:B*δ≤log B) (margin:10^8≤c*δ) (o:|x|≤16) (t:ℕ) :
    let J:=periods B;let f:=frame (V J) c δ B
    t<1+time J → (orbit B (f x) Physical.zero t).E≤45*δ :=by
  intro J f early
  obtain ⟨nb,thin,b,_,cap,err⟩:=resources big lg dp beta band
  have bp:0<B:=by linarith only [big]
  have one (x:ℝ):orbit B (f x) Physical.zero 1=State.start (f x):=by simpa [orbit] using Physical.first B (f x)
  by_cases zero:t=0
  · subst t;change (0:ℝ)≤45*δ;positivity
  let u:=t-1
  have idx:t=1+u:=by dsimp only [u];omega
  rw [idx,orbit_add,one]
  have ld:u<time J:=by omega
  have d:(f x).δ=δ:=rfl
  have k:(f x).k=4:=rfl
  by_cases init:u<3
  · have drift:=energy_drift B (f x) (State.start (f x)) k dp.le u
    rw [d] at drift
    have initial:(State.start (f x)).E≤0:=by dsimp only [State.start];rw [k,d];linarith only [dp]
    have up:(u:ℝ)≤3:=by exact_mod_cast init.le
    nlinarith only [(abs_le.mp drift).2,initial,mul_le_mul_of_nonneg_right up dp.le,dp]
  let i:=(u-3)/11
  let r:=(u-3)%11
  have eq:u=time i+r:=by dsimp only [i,r,time];omega
  have le:i≤J:=by dsimp only [i,time] at *;omega
  have small:(r:ℝ)≤10:=by exact_mod_cast (by dsimp only [r];omega : r≤10)
  obtain ⟨G,C,_,sp,_⟩:=geometry nb dp (by nlinarith only [thin]) b o margin
  have s:(f x).s∈Icc 0 (f x).δ:=⟨sp.le,by change (f x).s≤δ;have z:(f x).s≤δ/10000:=G.scale.2;linarith only [z,dp]⟩
  obtain ⟨_,_,_,all⟩:=burn C J (by linarith only [nb]) dp.le (by change 1000*V (periods B)*δ≤1;nlinarith only [thin]) b o rfl rfl s cap
  have heat:=all i le
  have err' : 3*(time J:ℝ)*exp (-(B*(1/(100*V J))))≤δ:=(mul_le_mul_iff_right₀ bp).mp (by linarith only [beta,err])
  have drift:=energy_drift B (f x) (run B (f x) i) k dp.le r
  rw [d] at drift
  rw [eq,orbit_add];change (orbit B (f x) (run B (f x) i) r).E≤45*δ
  nlinarith only [(abs_le.mp drift).2,heat,err',mul_le_mul_of_nonneg_right small dp.le,dp]

end LogisticUniformCollision.ShortSeed
