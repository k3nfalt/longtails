import LongTails.Proofs.SeparableLogisticRelay.ShortSeedEntry
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedResources
import LongTails.Proofs.SeparableLogisticRelay.CollisionExecution
import LongTails.Proofs.SeparableLogisticRelay.RelaySeedSlow

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma cold_scale {B:ℝ} (big:10^8≤B):exp (-B/1000)≤1/B:=by
  have bp:0<B:=by linarith only [big]
  have s:=pow_div_factorial_le_exp (B/1000) (by positivity) 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one] at s
  rw [neg_div,exp_neg,←one_div]
  apply one_div_le_one_div_of_le bp
  nlinarith only [s,mul_le_mul_of_nonneg_right big bp.le]

lemma prepared {B c δ:ℝ} (big:10^80≤B) (lg:1≤log B) (dp:0<δ) (beta:1≤B*δ)
    (band:B*δ≤log B) (margin:10^8≤c*δ) :
    let J:=periods B;let f:=frame (V J) c δ B;let M:=⌊3/(418*δ)⌋₊
    let n:=1+time J+3*M;let v:=fun x=>orbit B (f x) Physical.zero n
    span (fun x=>((v x).X (f x) B+8)/16) (fun x=>|x|≤16 ∧
      W (v x) (f x)∈Icc (1871/10000:ℝ) (1879/10000) ∧
      (v x).E∈Icc (-(21/1000):ℝ) (-(19/1000):ℝ) ∧
      ∀t<n,(orbit B (f x) Physical.zero t).E≤45*δ) :=by
  intro J f M n v
  obtain ⟨nb,thin,b,thick,cap,err⟩:=resources big lg dp beta band
  have en:100≤B*(V J*δ):=by linarith only [lg,thick]
  obtain ⟨ready,enter⟩:=entry J nb dp thin b margin en cap err
  have F:ContinuousFrame f:=continuous (V J) c δ B
  have orig:ContinuousState (fun x=>State.start (f x)):=by
    rcases F with ⟨d,t,k,s⟩;constructor <;> dsimp only [State.start] <;> fun_prop
  let w:=fun x=>run B (f x) J
  have CW:ContinuousState w:=iter f F B _ orig _
  have bp:0<B:=by linarith only [big]
  have dim:δ≤1/1000000:=by nlinarith only [mul_le_mul_of_nonneg_right nb dp.le,thin]
  have nz:exp (-B/1000)≤1/1000000:=(cold_scale (by linarith only [big])).trans ((div_le_iff₀ bp).mpr (by linarith only [big]))
  obtain ⟨a,b',ab,ends,h⟩:=low_prepare (by linarith only [big]) nz dp dim f w F CW (fun x=>|x|≤16)
    (fun x o=>(ready x o).1) (fun _ _=>rfl) (fun x o=>(ready x o).2) enter
  have one (x:ℝ):orbit B (f x) Physical.zero 1=State.start (f x):=by simpa [orbit] using Physical.first B (f x)
  have seed (x:ℝ):orbit B (f x) Physical.zero (1+time J)=w x:=by rw [orbit_add,one];rfl
  have endpt (x:ℝ):v x=orbit B (f x) (w x) (3*M):=by dsimp only [v,n];rw [orbit_add,seed]
  refine ⟨a,b',ab,by simpa only [endpt] using ends,?_⟩
  intro x hx
  obtain ⟨⟨o,ww,ee,past⟩,raw⟩:=h x hx
  refine ⟨⟨o,endpt x ▸ ww,endpt x ▸ ee,?_⟩,by simpa only [endpt] using raw⟩
  intro t bound
  by_cases late:1+time J≤t
  · have idx:t=1+time J+(t-(1+time J)):=by omega
    have ln:t-(1+time J)<3*M:=by change t<1+time J+3*M at bound;omega
    have p:=past _ ln
    rw [idx,orbit_add,seed];linarith only [p,dp]
  have early:t<1+time J:=by omega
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
