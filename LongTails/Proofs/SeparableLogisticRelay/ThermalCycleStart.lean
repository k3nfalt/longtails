import LongTails.Proofs.SeparableLogisticRelay.MovingThermal
import LongTails.Proofs.SeparableLogisticRelay.RampThermal
import LongTails.Proofs.SeparableLogisticRelay.ThermalResources
import LongTails.Proofs.SeparableLogisticRelay.RelayCyclePrepare

namespace LogisticUniformCollision.Balanced

open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
open LongTails.Proofs.SeparableLogisticRelayThermostat

structure ThermalCore (B D : ℝ) (f : Frame) : Prop where
  c : Coeff f
  phase : f.θ∈Icc (74/100:ℝ) (3/4)
  k : f.k=4
  δ : f.δ∈Icc (0:ℝ) (1/100000)
  s : f.s∈Icc (0:ℝ) f.δ
  heat : B*f.δ∈Icc (1:ℝ) D
  noise : Real.exp (-B/1000)≤Reset.ε₀

structure ThermalFloor (B T : ℝ) (f : Frame) (w : State) : Prop where
  odds : U f w B∈Icc (8*(B*f.δ)) (14*T)
  h : w.h∈Icc (1/8:ℝ) (28/100)

structure ThermalWeak (B D T : ℝ) (N : ℕ) (f : Frame) (w : State) : Prop where
  live : ∀ i<N,∃a,1/(1+100*(D*T))≤weights B f (orbit B f w i) a
  gain : U f (orbit B f w N) B-U f w B∈Icc ((B*f.δ)*T/10) (8*(B*f.δ)*T)
  range : U f (orbit B f w N) B∈Icc (T/10) (22*D*T)
  height : (orbit B f w N).h∈Icc (1/8:ℝ) (w.h+f.s/100)

structure ThermalRamp (B D T : ℝ) (j : ℕ) (f : Frame) (m : State) : Prop where
  live : ∀ i<j,∃a,1/(1+100*(D*T))≤weights B f (orbit B f m i) a
  energy : y f (orbit B f m j) B-y f m B∈Icc (-(B*f.δ)) (2*(B*f.δ))
  range : U f (orbit B f m j) B∈Icc (T/300) (100*D*T)
  height : (orbit B f m j).h∈Icc (1/8:ℝ) (m.h+f.s/100)

lemma thermal_prep {B D:ℝ} (b:10^50≤B) (j:ℕ) (big:80≤j) (d1:1≤D)
    (band:8*D≤Real.log ((2:ℝ)^j)) (scaled:10^6*D*(2:ℝ)^j≤B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O) (g:∀x,O x→ThermalCore B D (f x))
    (fresh:∀x,O x→ThermalFloor B ((2:ℝ)^j) (f x) (w x)):
    let N:ℕ:=2^j;let T:ℝ:=2^j;let m:=fun x=>orbit B (f x) (w x) N
    let v:=fun x=>orbit B (f x) (m x) j
    span (fun x=>(u (f x) (v x) B+T)/(2*T)) (fun x=>O x ∧ ThermalWeak B D T N (f x) (w x) ∧ ThermalRamp B D T j (f x) (m x)):=by
  intro N T m v
  have nt:(N:ℝ)=T:=by dsimp only [N,T];push_cast;rfl
  obtain ⟨scale,pay1,pay2,_,_,t1,rt⟩:=thermal_resources j big d1 band scaled
  obtain ⟨Tp,_,_⟩:=powers j big
  change 10^22≤T at Tp
  obtain ⟨bp,A,ts,res,jb,_,_⟩:=resources j big scale
  have tpos:0<T:=zero_lt_one.trans_le t1
  have dt:=mul_le_mul_of_nonneg_right d1 tpos.le
  have heat (x:ℝ) (o:O x):0<B*(f x).δ:=zero_lt_one.trans_le (g x o).heat.1
  have bounds (x:ℝ) (o:O x):8*(B*(f x).δ)≤U (f x) (w x) B ∧ U (f x) (w x) B≤14*T:=(fresh x o).odds
  have start (x:ℝ) (o:O x):1≤U (f x) (w x) B:=by linarith only [(bounds x o).1,(g x o).heat.1]
  have phase (x:ℝ) (o:O x):(f x).θ∈Icc (0:ℝ) 1:=⟨by linarith only [(g x o).phase.1],by linarith only [(g x o).phase.2]⟩
  have wcap (x:ℝ) (o:O x):100*(U (f x) (w x) B+8*(B*(f x).δ)*N)≤B:=by
    rw [nt];nlinarith only [scaled,(bounds x o).2,mul_le_mul_of_nonneg_right (g x o).heat.2 tpos.le,dt,tpos]
  obtain ⟨l,q,lq,ed,each⟩:=hot_extend b f w CF CW O input N (fun x o=>(g x o).c) phase (fun x o=>(g x o).k)
    (fun x o=>(g x o).s.1) start (fun x o=>(fresh x o).h.1) (fun x o=>(heat x o).le) (fun x o=>(bounds x o).1) wcap
  let O1:=fun x=>O x ∧ ThermalWeak B D T N (f x) (w x)
  have first:span (fun x=>(u (f x) (m x) B+1)/2) O1:=by
    refine ⟨l,q,lq,ed,?_⟩;intro x hx;obtain ⟨⟨o,path,lo,hi,height⟩,raw⟩:=each x hx
    change U (f x) (w x) B+(B*(f x).δ/10)*N≤U (f x) (m x) B at lo
    change U (f x) (m x) B≤U (f x) (w x) B+8*(B*(f x).δ)*N at hi
    rw [nt] at lo hi
    have leT:=mul_le_mul_of_nonneg_right (g x o).heat.2 tpos.le
    refine ⟨⟨o,⟨fun i il=>?_,⟨by linarith only [lo],by linarith only [hi]⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,raw⟩
    · apply active_pair (by linarith only [(g x o).c.aa.1]) (100*(D*T))
      have ic:(i:ℝ)≤T:=nt ▸ (show (i:ℝ)≤N by exact_mod_cast il.le)
      nlinarith only [(path i il).2,mul_le_mul_of_nonneg_left ic (heat x o).le,(bounds x o).2,leT,dt,tpos]
    · nlinarith only [lo,start x o,mul_le_mul_of_nonneg_right (g x o).heat.1 tpos.le]
    · nlinarith only [hi,(bounds x o).2,dt,leT]
    · exact (fresh x o).h.1.trans (Replay.height _ _ _ _ (g x o).s.1).1
    · change (m x).h≤(w x).h+((N:ℝ)/B)*(f x).s at height
      rw [nt] at height
      have cut:T/B≤1/100:=(div_le_iff₀ bp).mpr (by linarith only [scale,Tp])
      nlinarith only [height,mul_le_mul_of_nonneg_right cut (g x o).s.1]
  have pp : 0≤(j:ℝ)/(T/300)+3*(2:ℝ)^j/B := by positivity
  obtain ⟨a,d,ad,ends,all⟩:=thermal_launch b f m CF (iter f CF B w CW N) O1 first j (fun x o=>(g x o.1).c) (fun x o=>phase x o.1)
    (fun x o=>(g x o.1).k) (fun x o=>(g x o.1).s.1)
    (fun x o=>by change 2*(T/300)≤U (f x) (m x) B;linarith only [o.2.range.1,tpos]) (fun x o=>o.2.height.1)
    (fun x o=>(heat x o.1).le) (by change 1≤T/300;linarith only [A])
    (fun x o=>by linarith only [o.2.range.2,scaled,mul_pos (zero_lt_one.trans_le d1) tpos]) ts res jb
    (fun x o=>(mul_le_mul_of_nonneg_right (g x o.1).heat.2 pp).trans pay1)
    (fun x o=>by nlinarith only [pay2,mul_le_mul_of_nonneg_right (g x o.1).heat.2 (div_nonneg (Nat.cast_nonneg j) bp.le)])
  refine ⟨a,d,ad,ends,?_⟩;intro x hx;obtain ⟨⟨o,path,lo,hi,height,en⟩,raw⟩:=all x hx
  refine ⟨⟨o.1,o.2,⟨fun i il=>?_,en,⟨lo,?_⟩,⟨?_,height⟩⟩⟩,raw⟩
  · apply active_pair (by linarith only [(g x o.1).c.aa.1]) (100*(D*T))
    nlinarith only [(path i il).2,o.2.range.2,dt,tpos]
  · nlinarith only [hi,o.2.range.2,dt,tpos]
  · exact o.2.height.1.trans (Replay.height _ _ _ _ (g x o.1).s.1).1

end LogisticUniformCollision.Balanced
