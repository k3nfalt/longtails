import LongTails.Proofs.SeparableLogisticRelay.WideThermalDuration
import LongTails.Proofs.SeparableLogisticRelay.WideThermalChart
import LongTails.Proofs.SeparableLogisticRelay.WideThermalFlip

namespace LogisticUniformCollision.Balanced.Wide

open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

structure Traced (B β:ℝ) (K:ℕ) (f:Frame) (w:State):Prop where
  live:∀ i < K,∃a,1/(1+B*exp (β/100))≤weights B f (orbit B f w i) a
  low:log B-100≤y f (orbit B f w K) B
  high:y f (orbit B f w K) B≤log B+β/100
  height:(orbit B f w K).h∈Icc w.h (w.h+f.s/100)

lemma traverse {B β δ:ℝ} (big:10^50≤B) (dp:0<δ) (du:δ≤1/100) (scale:B*δ=β)
    (temp:2000≤log β) (band:1000*β≤log B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (core:∀x,O x→ThermalCore B β (f x)) (pitch:∀x,O x→(f x).δ=δ)
    (start:∀x,O x→y (f x) (w x) B∈Icc 0 (log B)) (ht:∀x,O x→1/8≤(w x).h)
    (input:span (fun x=>(u (f x) (w x) B/width B (y (f x) (w x) B)+1)/2) O):
    let K:=duration β δ;let v:=fun x=>orbit B (f x) (w x) K
    span (fun x=>(u (f x) (v x) B/width B (y (f x) (v x) B)+1)/2) (fun x=>O x ∧ Traced B β K (f x) (w x)):=by
  intro K v
  let p:=fun (x:ℝ) (i:ℕ)=>orbit B (f x) (w x) i
  let X:=fun (i:ℕ) (x:ℝ)=>u (f x) (p x i) B
  let Y:=fun (i:ℕ) (x:ℝ)=>y (f x) (p x i) B
  let A:=fun (i:ℕ) (x:ℝ)=>width B (Y i x)
  have bp:0<B:=by linarith only [big]
  have bpos:0<β:=scale ▸ mul_pos bp dp
  have heat:1000≤β:=by linarith only [log_le_sub_one_of_pos bpos,temp]
  obtain ⟨cost,top,_,pow⟩:=duration_bound dp du temp bpos scale
  have chi (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).l
  have cy (i:ℕ):Continuous (Y i):=continuous_const.mul (iter f CF B w CW i).e
  have ca (i:ℕ):Continuous (A i):=by dsimp only [A,width,excess];exact continuous_const.add (continuous_const.mul (continuous_const.max ((cy i).sub continuous_const)))
  have ap (i:ℕ) (x:ℝ):0<A i x:=by change 0<16+2*max 0 (Y i x-log B);linarith only [le_max_left 0 (Y i x-log B)]
  have info (x:ℝ) (o:O x) (i:ℕ) (le:i≤K) (hist:∀ j ≤ i,|X j x|≤A j x):=
    prefix_path big (core x o).c (core x o).k (core x o).δ.1 (by linarith only [(core x o).δ.2])
      (by linarith only [(core x o).phase.1]) (core x o).s.1 (by rw [pitch x o,scale];exact band)
      (by rw [pitch x o,scale];exact heat) (start x o).2 (ht x o) K i le (by rw [pitch x o,scale];exact pow) hist
  have first (i:ℕ) (le:i<K) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x)
      (site:|X i x|≤A i x):=
    info x o i le.le (fun j l=>by rcases lt_or_eq_of_le l with e|rfl;exact past _ e;exact site)
  have edges (i:ℕ) (le:i<K) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x) (site:|X i x|≤A i x):=
    by
      obtain ⟨upper,order,_⟩:=first i le x o past site
      change Y i x≤log B+(B*(f x).δ)/100 at upper;rw [pitch x o,scale] at upper
      have inc:=order 0 (Nat.zero_le i)
      change y (f x) (w x) B≤Y i x at inc
      let G:=core x o
      have a:=endpoints big G.c G.k G.δ.1 (by linarith only [G.δ.2]) ⟨by linarith only [G.phase.1],by linarith only [G.phase.2]⟩
        ((ht x o).trans (Replay.height (f x) B (w x) i G.s.1).1) ((start x o).1.trans inc)
        (by change Y i x≤_;linarith only [upper,band,heat]) (s:=A i x) le_rfl
        (by change 16+2*max 0 (Y i x-log B)≤10*log B
            rcases le_total (Y i x-log B) 0 with low|up
            · rw [max_eq_left low];linarith only [band,heat]
            · rw [max_eq_right up];linarith only [upper,band,heat])
      exact a
  have transition (i:ℕ) (le:i<K) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x):
      (X i x= -A i x→A (i+1) x≤X (i+1) x) ∧ (X i x=A i x→X (i+1) x≤ -A (i+1) x):=by
    have a:0≤A i x:=(ap i x).le
    constructor <;> intro e
    · have h:|X i x|≤A i x:=by rw [e,abs_neg,abs_of_nonneg a]
      have z:=(edges i le x o past h).1 e
      rw [←show p x (i+1)=realStep B (f x) (p x i) from at_step B (f x) (w x) i] at z
      change 3*A i x+A (i+1) x≤X (i+1) x at z;linarith only [z,a]
    · have h:|X i x|≤A i x:=by rw [e,abs_of_nonneg a]
      have z:=(edges i le x o past h).2 e
      rw [←show p x (i+1)=realStep B (f x) (p x i) from at_step B (f x) (w x) i] at z
      change X (i+1) x≤ -(3*A i x+A (i+1) x) at z;linarith only [z,a]
  obtain ⟨l,r,lr,ends,all⟩:=adaptive_strip X A chi ca ap input transition
  refine ⟨l,r,lr,ends,?_⟩
  intro x hx;obtain ⟨⟨o,path⟩,last⟩:=all x hx
  let G:=core x o
  obtain ⟨high,ord,cap⟩:=info x o K le_rfl path
  have δeq:=pitch x o
  have low:=finish_height big G.c G.k G.δ.1 (ht x o) G.s.1 (start x o).1 (by linarith only [band,heat]) K
    (by rw [δeq];exact cost) (fun i l=>⟨(info x o i l (fun j le=>path j (le.trans l))).2.1 0 (Nat.zero_le _),ord i l⟩) path
  rw [δeq,scale] at high
  have bh:((K:ℝ)/B)≤1/100:=(div_le_iff₀ bp).mpr (by linarith only [top])
  refine ⟨⟨o,⟨?_,low,high,⟨(Replay.height (f x) B (w x) K G.s.1).1,?_⟩⟩⟩,last⟩
  · intro i il
    have z:y (f x) (p x i) B≤log B+β/100:=(ord i il.le).trans high
    have bound:=exp_le_exp.mpr z
    rw [exp_add,exp_log bp] at bound
    exact active_pair (by linarith only [G.c.aa.1]) _ bound
  · nlinarith only [cap,mul_le_mul_of_nonneg_right bh G.s.1]

end LogisticUniformCollision.Balanced.Wide
