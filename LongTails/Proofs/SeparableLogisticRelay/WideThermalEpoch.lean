import LongTails.Proofs.SeparableLogisticRelay.WideThermalEntry
import LongTails.Proofs.SeparableLogisticRelay.WideThermalTraverse
import LongTails.Proofs.SeparableLogisticRelay.WideThermalRamp
import LongTails.Proofs.SeparableLogisticRelay.WideThermalReset

namespace LogisticUniformCollision.Balanced.Wide

open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

structure Epoch (B β : ℝ) (N : ℕ) (f : Frame) (w : State) : Prop where
  live : ∀ i < N, ∃a, 1/(1+100*B*exp (β/100+1)) ≤ weights B f (orbit B f w i) a
  range : 8*β ≤ U f (orbit B f w N) B ∧ 1600*U f (orbit B f w N) B ≤ B
  lower : w.h ≤ (orbit B f w N).h
  height : (orbit B f w N).h ≤ w.h+2*f.s

lemma epoch {B β δ:ℝ} (big:10^50≤B) (dp:0<δ) (du:δ≤1/100) (scale:B*δ=β)
    (temp:2000≤log β) (band:1000*β≤log B) (size:exp 100≤log B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (core:∀x,O x→ThermalCore B β (f x)) (pitch:∀x,O x→(f x).δ=δ)
    (ht:∀x,O x→(w x).h∈Icc (1/8:ℝ) (28/100))
    (energy:∀x,O x→8*β≤U (f x) (w x) B ∧ 1600*U (f x) (w x) B≤B)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O):
    let N:=1+duration β δ+rampTime B+4
    span (fun x=>(u (f x) (orbit B (f x) (w x) N) B+1)/2) (fun x=>O x ∧ Epoch B β N (f x) (w x)):=by
  intro N
  let K:=duration β δ
  let J:=rampTime B
  let v:=fun x=>realStep B (f x) (w x)
  let m:=fun x=>orbit B (f x) (v x) K
  let z:=fun x=>orbit B (f x) (m x) J
  let t:=fun x=>orbit B (f x) (z x) 4
  have bp:0<B:=by linarith only [big]
  have bpos:0<β:=scale ▸ mul_pos bp dp
  have heat:2000≤β:=by linarith only [temp,log_le_sub_one_of_pos bpos]
  have sc (x) (o:O x):B*(f x).δ=β:=by rw [pitch x o,scale]
  let O₁:=fun x=>O x ∧ y (f x) (v x) B∈Icc 0 (log B) ∧ (v x).h∈Icc (w x).h ((w x).h+(f x).s/100) ∧
    ∃a,1/(1+B)≤weights B (f x) (w x) a
  let O₂:=fun x=>O₁ x ∧ Traced B β K (f x) (v x)
  let O₃:=fun x=>O₂ x ∧ Ramped B β J (f x) (m x)
  have h1:span (fun x=>(u (f x) (v x) B/width B (y (f x) (v x) B)+1)/2) O₁:=
    prepare big (by linarith only [heat]) f w CF CW O core sc (fun x o=>(ht x o).1) energy input
  have cv:ContinuousState v:=advance f CF B w CW
  have cm:ContinuousState m:=iter f CF B v cv K
  have cz:ContinuousState z:=iter f CF B m cm J
  have hv (x) (o:O₁ x):1/8≤(v x).h:=(ht x o.1).1.trans o.2.2.1.1
  have h2:span (fun x=>(u (f x) (m x) B/width B (y (f x) (m x) B)+1)/2) O₂:=
    traverse big dp du scale temp band f v CF cv O₁ (fun x o=>core x o.1) (fun x o=>pitch x o.1)
      (fun _ o=>o.2.1) hv h1
  have h3:span (fun x=>(u (f x) (z x) B+5*log B)/(2*(5*log B))) O₃:=
    ramp big dp du scale (by linarith only [heat]) band size f m CF cm O₂
      (fun x o=>core x o.1.1) (fun x o=>pitch x o.1.1) (fun _ o=>⟨o.2.low,o.2.high⟩)
      (fun x o=>(hv x o.1).trans o.2.height.1) h2
  have lag (x) (o:O₃ x):(z x).h≤(w x).h+3*(f x).s/100:=by
    have a:(v x).h≤(w x).h+(f x).s/100:=o.1.1.2.2.1.2
    have b:(m x).h≤(v x).h+(f x).s/100:=o.1.2.height.2
    have c:(z x).h≤(m x).h+(f x).s/100:=o.2.height.2
    linarith only [a,b,c]
  have active (x) (o:O₃ x):10^6≤U (f x) (z x) B:=by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp

    rw [log_pow,log_exp,Nat.cast_ofNat]
    have l:log B-100≤y (f x) (z x) B:=o.2.low
    linarith only [l,band,heat,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  have cap (x) (o:O₃ x):U (f x) (z x) B≤B^2:=by
    have h:y (f x) (z x) B≤log B+β/100+1:=o.2.high
    calc U (f x) (z x) B≤exp (2*log B):=exp_le_exp.mpr (by linarith only [h,band,heat])
         _ = B^2 :=by rw [two_mul,exp_add,exp_log bp,pow_two]
  have rr (x) (o:O₃ x):=reset big (core x o.1.1.1) (by linarith only [heat]) band (w:=z x)
    (show (z x).h∈Icc (1/8:ℝ) (3/10) from ⟨((hv x o.1.1).trans o.1.2.height.1).trans o.2.height.1,
      by linarith only [lag x o,(ht x o.1.1.1).2,(core x o.1.1.1).s.2,(core x o.1.1.1).δ.2]⟩) ⟨o.2.low,o.2.high⟩
  obtain ⟨a,b,ab,ends,all⟩:=select_reset f z CF cz O₃ h3 big (by linarith only [band,heat])
    (by linarith only [log_room big,band,heat]) (by rw [log_pow,Nat.cast_ofNat];linarith only [band,heat]) active cap
    (fun x o=>(core x o.1.1.1).c) (fun x o=>(core x o.1.1.1).phase) rr
  have one (x):orbit B (f x) (w x) 1=v x:=rfl
  have concat (x):orbit B (f x) (w x) N=t x:=by change orbit _ _ _ (1+K+J+4)=_;rw [orbit_add,orbit_add,orbit_add,one]
  refine ⟨a,b,ab,by simpa only [concat] using ends,?_⟩
  intro x sx
  obtain ⟨⟨⟨o,_⟩,pivot,ret⟩,raw⟩:=all x sx
  let g:=core x o.1.1.1
  have post:=returned bp (by linarith only [heat]:1000≤β) band (sc x o.1.1.1) ⟨o.2.low,o.2.high⟩ ret
  change y (f x) (t x) B∈Icc _ _ at post
  have odds:8*β≤U (f x) (t x) B ∧ 1600*U (f x) (t x) B≤B:=by
    constructor
    · change _≤exp (y (f x) (t x) B);linarith only [post.1,band,heat,add_one_le_exp (y (f x) (t x) B)]
    · have e:y (f x) (t x) B+β≤log B:=by linarith only [post.2]
      have pr:=exp_le_exp.mpr e
      rw [exp_add,exp_log bp] at pr
      have k:1600≤exp β:=by linarith only [heat,add_one_le_exp β]
      change _*exp _≤_;nlinarith only [pr,mul_le_mul_of_nonneg_right k (exp_pos (y (f x) (t x) B)).le]
  have ep:1≤exp (β/100+1):=one_le_exp_iff.mpr (by linarith only [heat])
  have et:exp (β/100)≤exp (β/100+1):=exp_le_exp.mpr (by linarith)
  have den:0<1+100*B*exp (β/100+1):=by positivity
  have weaken {D:ℝ} (p:0≤D) (h:D≤100*B*exp (β/100+1)):1/(1+100*B*exp (β/100+1))≤1/(1+D):=
    one_div_le_one_div_of_le (by linarith only [p]) (by linarith only [h])
  have L (i:ℕ) (il:i<N):∃a,1/(1+100*B*exp (β/100+1))≤weights B (f x) (orbit B (f x) (w x) i) a:=by
    by_cases e:i=0
    · subst i;obtain ⟨a,h⟩:=o.1.1.2.2.2
      exact ⟨a,(weaken bp.le (by nlinarith only [mul_le_mul_of_nonneg_left ep bp.le,bp])).trans h⟩
    by_cases tr:i<1+K
    · rw [show i=1+(i-1) by omega,orbit_add,one]
      obtain ⟨a,h⟩:=o.1.2.live (i-1) (by omega)
      exact ⟨a,(weaken (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left et bp.le,mul_pos bp (exp_pos (β/100+1))])).trans h⟩
    by_cases ra:i<1+K+J
    · rw [show i=(1+K)+(i-(1+K)) by omega,orbit_add,orbit_add,one]
      obtain ⟨a,h⟩:=o.2.live (i-(1+K)) (by omega)
      exact ⟨a,(weaken (by positivity) (by nlinarith only [mul_pos bp (exp_pos (β/100+1))])).trans h⟩
    · rw [show i=(1+K+J)+(i-(1+K+J)) by omega,orbit_add,orbit_add,orbit_add,one]
      obtain ⟨a,h⟩:=reset_live (by linarith only [big]:100≤B) ret pivot.1 (i-(1+K+J)) (by change i<1+K+J+4 at il;omega)
      exact ⟨a,(weaken (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left ep bp.le])).trans h⟩
  refine ⟨⟨o.1.1.1,⟨L,concat x ▸ odds,(Replay.height _ _ _ _ g.s.1).1,?_⟩⟩,by simpa only [concat] using raw⟩
  rw [concat]
  have stop:(t x).h-(z x).h≤(101/100)*(f x).s:=ret.height.2
  linarith only [stop,lag x o,g.s.1]

end LogisticUniformCollision.Balanced.Wide
