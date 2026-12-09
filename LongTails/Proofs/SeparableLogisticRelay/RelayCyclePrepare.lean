import LongTails.Proofs.SeparableLogisticRelay.RelayContactLoss
import LongTails.Proofs.SeparableLogisticRelay.RelayCycleScale
import LongTails.Proofs.SeparableLogisticRelay.RelayCycleReset
import LongTails.Proofs.SeparableLogisticRelay.RelayRampChart
namespace LogisticUniformCollision.Balanced
open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
structure Core (B:ℝ) (f:Frame):Prop where
  c:Coeff f
  phase:f.θ∈Icc (74/100:ℝ) (3/4)
  k:f.k=4
  δ:f.δ∈Icc (0:ℝ) (1/100000)
  s:f.s∈Icc (0:ℝ) f.δ
  β:B*f.δ∈Icc (1/2000:ℝ) (1/1000)
  noise:Real.exp (-B/1000)≤Reset.ε₀
structure Floor (B T:ℝ) (f:Frame) (w:State):Prop where
  U:Balanced.U f w B∈Icc (T/100) (32*T)
  h:w.h∈Icc (1/8:ℝ) (28/100)
structure WeakInfo (B T:ℝ) (N:ℕ) (f:Frame) (w:State):Prop where
  live:∀ i < N, ∃a,1/(1+100*T)≤weights B f (orbit B f w i) a
  gain:U f (orbit B f w N) B-U f w B∈Icc ((B*f.δ)*T/10) (8*(B*f.δ)*T)
  range:U f (orbit B f w N) B∈Icc (T/100) (33*T)
  height:(orbit B f w N).h∈Icc (1/8:ℝ) (w.h+f.s/100)
structure RampInfo (B T:ℝ) (j:ℕ) (f:Frame) (m:State):Prop where
  live:∀ i < j, ∃a,1/(1+100*T)≤weights B f (orbit B f m i) a
  energy:y f (orbit B f m j) B-y f m B∈Icc (-(B*f.δ)) (2*(B*f.δ))
  range:U f (orbit B f m j) B∈Icc (T/300) (100*T)
  height:(orbit B f m j).h∈Icc (1/8:ℝ) (m.h+f.s/100)
lemma prep {B:ℝ} (b:10^50≤B) (j:ℕ) (big:80≤j) (scale:10^6*(2:ℝ)^j≤B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O) (g:∀x,O x→Core B (f x))
    (fresh:∀x,O x→Floor B ((2:ℝ)^j) (f x) (w x)):
    let N:ℕ:=2^j;let T:ℝ:=2^j;let m:=fun x=>orbit B (f x) (w x) N
    let v:=fun x=>orbit B (f x) (m x) j
    span (fun x=>(u (f x) (v x) B+T)/(2*T)) (fun x=>O x ∧ WeakInfo B T N (f x) (w x) ∧ RampInfo B T j (f x) (m x)):=by
  intro N T m v
  have nt:(N:ℝ)=T:=by dsimp only [N,T];push_cast;rfl
  obtain ⟨Tp,jl,lg⟩:=powers j big
  change 10^22≤T at Tp
  obtain ⟨bp,A,ts,res,jb,ub,_⟩:=resources j big scale
  have tpos:0<T:=by linarith only [Tp]
  have bx (x:ℝ) (o:O x):B*(f x).δ∈Icc (0:ℝ) (1/100):=⟨by linarith only [(g x o).β.1],by linarith only [(g x o).β.2]⟩
  have phase (x:ℝ) (o:O x):(f x).θ∈Icc (0:ℝ) 1:=⟨by linarith only [(g x o).phase.1],by linarith only [(g x o).phase.2]⟩
  have wcap (x:ℝ) (o:O x):100*(U (f x) (w x) B+8*(B*(f x).δ)*N)≤B:=by
    rw [nt];nlinarith only [scale,(fresh x o).U.2,mul_le_mul_of_nonneg_right (g x o).β.2 tpos.le,Tp]
  obtain ⟨l,q,lq,ed,each⟩:=extend b f w CF CW O input N (fun x o=>(g x o).c) phase (fun x o=>(g x o).k)
    (fun x o=>(g x o).s.1) (fun x o=>by linarith only [(fresh x o).U.1,Tp]) (fun x o=>(fresh x o).h.1) bx wcap
  let O1:=fun x=>O x ∧ WeakInfo B T N (f x) (w x)
  have first:span (fun x=>(u (f x) (m x) B+1)/2) O1:=by
    refine ⟨l,q,lq,ed,?_⟩;intro x hx;obtain ⟨⟨o,path,lo,hi,height⟩,raw⟩:=each x hx
    change U (f x) (w x) B+(B*(f x).δ/10)*N≤U (f x) (m x) B at lo
    change U (f x) (m x) B≤U (f x) (w x) B+8*(B*(f x).δ)*N at hi
    rw [nt] at lo hi
    refine ⟨⟨o,⟨fun i il=>?_,⟨by linarith only [lo],by linarith only [hi]⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,raw⟩
    · apply active_pair (by linarith only [(g x o).c.aa.1]) (100*T)
      have ic:(i:ℝ)≤T:=nt ▸ (show (i:ℝ)≤N by exact_mod_cast il.le)
      nlinarith only [(path i il).2,mul_le_mul_of_nonneg_left ic (bx x o).1,(fresh x o).U.2,mul_le_mul_of_nonneg_right (g x o).β.2 tpos.le,Tp]
    · nlinarith only [lo,(fresh x o).U.1,mul_nonneg (bx x o).1 tpos.le]
    · nlinarith only [hi,(fresh x o).U.2,mul_le_mul_of_nonneg_right (g x o).β.2 tpos.le,Tp]
    · exact (fresh x o).h.1.trans (Replay.height _ _ _ _ (g x o).s.1).1
    · change (m x).h≤(w x).h+((N:ℝ)/B)*(f x).s at height
      rw [nt] at height
      have cut:T/B≤1/100:=(div_le_iff₀ bp).mpr (by linarith only [scale,Tp])
      nlinarith only [height,mul_le_mul_of_nonneg_right cut (g x o).s.1]
  obtain ⟨a,d,ad,ends,all⟩:=launch b f m CF (iter f CF B w CW N) O1 first j (fun x o=>(g x o.1).c) (fun x o=>phase x o.1)
    (fun x o=>(g x o.1).k) (fun x o=>(g x o.1).s.1)
    (fun x o=>by change 2*(T/300)≤U (f x) (m x) B;linarith only [o.2.range.1,tpos]) (fun x o=>o.2.height.1)
    (fun x o=>bx x o.1) (by change 1≤T/300;linarith only [A])
    (fun x o=>by linarith only [o.2.range.2,scale,Tp]) ts res jb
  refine ⟨a,d,ad,ends,?_⟩;intro x hx;obtain ⟨⟨o,path,lo,hi,height,en⟩,raw⟩:=all x hx
  refine ⟨⟨o.1,o.2,⟨fun i il=>?_,en,⟨lo,?_⟩,⟨?_,height⟩⟩⟩,raw⟩
  · apply active_pair (by linarith only [(g x o.1).c.aa.1]) (100*T)
    linarith only [(path i il).2,o.2.range.2,tpos]
  · linarith only [hi,o.2.range.2,tpos]
  · exact o.2.height.1.trans (Replay.height _ _ _ _ (g x o.1).s.1).1
end LogisticUniformCollision.Balanced
