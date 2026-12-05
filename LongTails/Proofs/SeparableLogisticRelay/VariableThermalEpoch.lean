import LongTails.Proofs.SeparableLogisticRelay.VariableThermalTraverse
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalRamp
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalReset
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalEntry
import LongTails.Proofs.SeparableLogisticRelay.AdjustableEpoch

namespace LogisticUniformCollision.Balanced.Wide.Variable
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

structure Cycle (B D δ ν:ℝ) (f:Frame) : Prop extends Profile B δ f where
  tx : f.θ=3/4
  k : f.k∈Icc (5/4:ℝ) (13/10)
  tiny : f.δ≤1/100000
  axisCap : f.s≤f.δ
  beta : 1000≤B*f.δ
  tuned : 64*ν≤f.k-5/4
  bottom : D≤(B*f.δ)*(f.k-5/4)
  top : 4*((B*f.δ)*(f.k-5/4))≤log B
  odds : 8*(B*f.δ)≤exp (log B/4)

structure Epoch (B D : ℝ) (N : ℕ) (f : Frame) (w : State) : Prop where
  live : ∀ i < N, ∃a, 1/(1+100*B*exp (D/100+1)) ≤ weights B f (orbit B f w i) a
  range : 8*(B*f.δ) ≤ U f (orbit B f w N) B ∧ 1600*U f (orbit B f w N) B ≤ B
  lower : w.h ≤ (orbit B f w N).h
  height : (orbit B f w N).h ≤ w.h+3*f.s

lemma epoch {B D δ ν:ℝ} (big:10^50≤B) (Dp:0<D) (dp:0<δ) (du:δ≤1/100) (cost:D≤B*δ)
    (temp:10000≤log D) (band:1000*D≤log B) (size:exp 100≤log B) (pay:600*δ*(log B)^2≤1)
    (error:exp (-B/1000)≤ν) (small:ν≤Reset.ε₀) (available:1≤ν*exp (log B-100))
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (core:∀x,O x→Cycle B D δ ν (f x))
    (ht:∀x,O x→100*log B≤B*(w x).h ∧ (w x).h≤28/100)
    (energy:∀x,O x→8*(B*(f x).δ)≤U (f x) (w x) B ∧ 1600*U (f x) (w x) B≤B)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O):
    let N:=1+duration D δ+rampTime B+4
    span (fun x=>(u (f x) (orbit B (f x) (w x) N) B+1)/2) (fun x=>O x ∧ Epoch B D N (f x) (w x)):=by
  intro N
  let K:=duration D δ
  let J:=rampTime B
  let v:=fun x=>realStep B (f x) (w x)
  let m:=fun x=>orbit B (f x) (v x) K
  let z:=fun x=>orbit B (f x) (m x) J
  let t:=fun x=>orbit B (f x) (z x) 4
  have bp:0<B:=by linarith only [big]
  have heat:10000≤D:=by linarith only [temp,log_le_sub_one_of_pos Dp]
  have lg:100≤log B:=by linarith only [band,heat]
  have sn (x) (o:O x):0<(f x).δ:=by linarith only [(core x o).low,dp]
  let O₁:=fun x=>O x ∧ B*(f x).δ≤U (f x) (v x) B ∧ y (f x) (v x) B∈Icc 0 (log B) ∧ (v x).h∈Icc (w x).h ((w x).h+(f x).s/100) ∧
    ∃a,1/(1+B)≤weights B (f x) (w x) a
  let O₂:=fun x=>O₁ x ∧ Traced B D K (f x) (v x)
  let O₃:=fun x=>O₂ x ∧ Ramped B D J (f x) (m x)
  have h1:span (fun x=>(u (f x) (v x) B/width B (y (f x) (v x) B)+1)/2) O₁:=
    prepare big lg f w CF CW O (fun x o=>(core x o).toProfile) (fun x o=>(core x o).beta) (fun x o=>(ht x o).1) energy input
  have cv:ContinuousState v:=advance f CF B w CW
  have cm:ContinuousState m:=iter f CF B v cv K
  have cz:ContinuousState z:=iter f CF B m cm J
  have hv (x) (o:O₁ x):100*log B≤B*(v x).h:=(ht x o.1).1.trans (mul_le_mul_of_nonneg_left o.2.2.2.1.1 bp.le)
  have h2:span (fun x=>(u (f x) (m x) B/width B (y (f x) (m x) B)+1)/2) O₂:=
    traverse big Dp dp du cost temp band f v CF cv O₁ (fun x o=>(core x o.1).toProfile) (fun _ o=>o.2.1)
      (fun _ o=>o.2.2.1) hv h1
  have h3:span (fun x=>(u (f x) (z x) B+5*log B)/(2*(5*log B))) O₃:=
    ramp big dp du (by linarith only [heat]) band size pay f m CF cm O₂
      (fun x o=>(core x o.1.1).toProfile) (fun _ o=>⟨o.2.low,o.2.high⟩)
      (fun x o=>(hv x o.1).trans (mul_le_mul_of_nonneg_left o.2.height.1 bp.le)) h2
  have lag (x) (o:O₃ x):(z x).h≤(w x).h+3*(f x).s/100:=by
    have a:(v x).h≤(w x).h+(f x).s/100:=o.1.1.2.2.2.1.2
    have b:(m x).h≤(v x).h+(f x).s/100:=o.1.2.height.2
    have c:(z x).h≤(m x).h+(f x).s/100:=o.2.height.2
    linarith only [a,b,c]
  have active (x) (o:O₃ x):10^6≤U (f x) (z x) B:=by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp

    rw [log_pow,log_exp,Nat.cast_ofNat]
    have l:log B-100≤y (f x) (z x) B:=o.2.low
    linarith only [l,band,heat,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  have cap (x) (o:O₃ x):U (f x) (z x) B≤B^2:=by
    have h:y (f x) (z x) B≤log B+D/100+1:=o.2.high
    calc U (f x) (z x) B≤exp (2*log B):=exp_le_exp.mpr (by linarith only [h,band,heat])
         _ = B^2 :=by rw [two_mul,exp_add,exp_log bp,pow_two]
  have rr (x) (o:O₃ x):=by
    let g:=core x o.1.1.1
    have ht':100*log B≤B*(z x).h:=(hv x o.1.1).trans (mul_le_mul_of_nonneg_left (o.1.2.height.1.trans o.2.height.1) bp.le)
    exact perform big g.co g.k g.tx ⟨(sn x o.1.1.1).le,g.tiny⟩ ⟨g.axis,g.axisCap⟩ error small available (by linarith only [heat]) band ht'
      (by linarith only [lag x o,(ht x o.1.1.1).2,g.axisCap,g.tiny]) ⟨o.2.low,o.2.high⟩
  obtain ⟨a,b,ab,ends,all⟩:=select_adjustable_reset f z CF cz O₃ h3 big (by linarith only [band,heat])
    (by linarith only [log_room big,band,heat]) (by rw [log_pow,Nat.cast_ofNat];linarith only [band,heat]) active cap
    (fun x o=>(core x o.1.1.1).co) (fun x o=>by rw [(core x o.1.1.1).tx];norm_num) rr
  have one (x):orbit B (f x) (w x) 1=v x:=rfl
  have concat (x):orbit B (f x) (w x) N=t x:=by change orbit _ _ _ (1+K+J+4)=_;rw [orbit_add,orbit_add,orbit_add,one]
  refine ⟨a,b,ab,by simpa only [concat] using ends,?_⟩
  intro x sx
  obtain ⟨⟨⟨o,site⟩,pivot,ret⟩,raw⟩:=all x sx
  let g:=core x o.1.1.1
  have last:|u (f x) (t x) B|≤1:=by
    change (_+1)/2∈Icc (0:ℝ) 1 at raw
    apply abs_le.mpr;constructor <;> linarith only [raw.1,raw.2]
  have dev:(f x).δ*(1+5*log B)≤1:=by
    have a:0≤1+5*log B:=by linarith only [lg]
    have b:=mul_le_mul_of_nonneg_right g.high a
    have sq:log B≤(log B)^2:=by nlinarith only [mul_le_mul_of_nonneg_right lg (by linarith only [lg]:0≤log B),lg]
    have w:=mul_le_mul_of_nonneg_left sq dp.le
    have c:=mul_le_mul_of_nonneg_left lg dp.le
    nlinarith only [b,pay,w,c,dp]
  have odds:=renew bp (sn x o.1.1.1) heat band g.tuned g.bottom g.top dev g.odds ⟨o.2.low,o.2.high⟩ site last ret
  have ep:1≤exp (D/100+1):=one_le_exp_iff.mpr (by linarith only [heat])
  have et:exp (D/100)≤exp (D/100+1):=exp_le_exp.mpr (by linarith)
  have den:0<1+100*B*exp (D/100+1):=by positivity
  have weaken {V:ℝ} (p:0≤V) (h:V≤100*B*exp (D/100+1)):1/(1+100*B*exp (D/100+1))≤1/(1+V):=
    one_div_le_one_div_of_le (by linarith only [p]) (by linarith only [h])
  have L (i:ℕ) (il:i<N):∃a,1/(1+100*B*exp (D/100+1))≤weights B (f x) (orbit B (f x) (w x) i) a:=by
    by_cases e:i=0
    · subst i;obtain ⟨a,h⟩:=o.1.1.2.2.2.2
      exact ⟨a,(weaken bp.le (by nlinarith only [mul_le_mul_of_nonneg_left ep bp.le,bp])).trans h⟩
    by_cases tr:i<1+K
    · rw [show i=1+(i-1) by omega,orbit_add,one]
      obtain ⟨a,h⟩:=o.1.2.live (i-1) (by omega)
      exact ⟨a,(weaken (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left et bp.le,mul_pos bp (exp_pos (D/100+1))])).trans h⟩
    by_cases ra:i<1+K+J
    · rw [show i=(1+K)+(i-(1+K)) by omega,orbit_add,orbit_add,one]
      obtain ⟨a,h⟩:=o.2.live (i-(1+K)) (by omega)
      exact ⟨a,(weaken (by positivity) (by nlinarith only [mul_pos bp (exp_pos (D/100+1))])).trans h⟩
    · rw [show i=(1+K+J)+(i-(1+K+J)) by omega,orbit_add,orbit_add,orbit_add,one]
      obtain ⟨a,h⟩:=AdjustableCycle.reset_live small (by linarith only [big]:100≤B) ret pivot.1 (i-(1+K+J)) (by change i<1+K+J+4 at il;omega)
      exact ⟨a,(weaken (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left ep bp.le])).trans h⟩
  refine ⟨⟨o.1.1.1,⟨L,concat x ▸ odds,(Replay.height _ _ _ _ g.axis).1,?_⟩⟩,by simpa only [concat] using raw⟩
  rw [concat]
  have stop:(t x).h-(z x).h≤2*(f x).s:=ret.height.2
  linarith only [stop,lag x o,g.axis]

end LogisticUniformCollision.Balanced.Wide.Variable
